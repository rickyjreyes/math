"""Forward electronic gap prediction. Input from catalogue limited to bin geometry."""
from pathlib import Path
import csv
import numpy as np
from scipy.ndimage import gaussian_filter1d
from scipy.special import logsumexp
from scipy.signal import find_peaks
O=Path("results")
I=Path("../cross-scale/inputs")
def save(name,head,rows):
    with (O/(name+".csv")).open("w",newline="") as f:
        w=csv.writer(f,lineterminator='\n');w.writerow(head.split());w.writerows(rows)
lo,hi=np.loadtxt(I/"nist_binned_spectrum.csv",delimiter=',',skiprows=1,usecols=(2,3),unpack=True)
x=(lo+hi)/2
K=np.linspace(.5,80,2500)
T=np.column_stack((np.ones_like(x),(x-x.mean())/x.std()))
X=np.stack([np.ones((len(K),len(x))),np.broadcast_to(T[:,1],(len(K),len(x))),np.cos(np.outer(K,x)),np.sin(np.outer(K,x))],axis=-1)
def fit(y,X):
    # Scale to probabilities and orthogonalize for tiny k.
    X,R=np.linalg.qr(X)
    y=y/y.sum()
    b=np.maximum(gaussian_filter1d(y,6,mode='nearest'),1e-13)
    b=b/b.sum()
    c=np.zeros((len(X),X.shape[2]))
    for _ in range(45):
        e=np.einsum('bnj,bj->bn',X,c)
        u=b*np.exp(e)
        grad=np.einsum('bnj,bn->bj',X,y-u)
        h=X.transpose(0,2,1)@(X*u[:,:,None])
        step=np.linalg.solve(h,grad[:,:,None])[:,:,0]
        c+=step/np.maximum(1,np.linalg.norm(step,axis=1)[:,None]/5)
        if abs(step).max()<1e-9:break
    assert abs(grad).max()<1e-8
    return 2*((e+np.log(b))@y-u.sum(axis=1)),np.linalg.solve(R,c[:,:,None])[:,:,0]
def scan(y):
    b,_=fit(y,T[None,:,:])
    v,c=fit(y,X)
    return v-b,c
if __name__=='__main__':
    res=[];curves=[];ys=[]
    for model in ['minimal','expanded','noMix','noSO','two','fock']:
        for size in [20,10,5,2.5]:
            tag=model+str(size)
            g,s,r,j=np.loadtxt(O/(tag+'.csv'),delimiter=',',skiprows=1,unpack=True)
            # Alternative detection limits. Binary support is a ceiling, not an assertion of E1 strength.
            for label,w in [('support',np.ones_like(r)),('weak',np.sqrt(r)),('photon',r*(j+1))]:
                y=np.histogram(np.log(g),bins=np.r_[lo,hi[-1]],weights=w)[0]
                score,coef=scan(y)
                best=score.argmax()
                res.append([tag,label,K[best],score[best],np.arctan2(-coef[best,3],coef[best,2]),(y>0).sum()])
                if size==2.5:
                    curves.append(score);ys.append(y/y.sum())
    save("peaks","model response k gain_per_line phase nonempty",res)
    header=" ".join(r[0]+"_"+r[1] for r in res if r[0].endswith("2.5"))
    save("curves","k "+header,zip(K,*curves))
    save("densities","x "+header,zip(x,*ys))
