"""Retrospective scoring. All targets enter here, after forward generation."""
from select_modes import O,I,save,scan,fit,X,K,T,x
from scipy.sparse import csr_matrix
from scipy.optimize import minimize_scalar
import json,csv,numpy as np
from numpy.polynomial import Polynomial as P
A=json.loads((I/'nist_summary.json').read_text())['best']['k_best']
B=json.loads((I/'gwtc_v4_frozen_structured_null.json').read_text())['k_pred']
nom=np.exp(2*np.pi/B)
def electronic():
    y=np.loadtxt(I/'nist_binned_spectrum.csv',delimiter=',',skiprows=1,usecols=1)
    obs,c=scan(y)
    i=obs.argmax()
    assert abs(K[i]-A)<1e-8 and abs(obs[i]*y.sum()-315.72766)<.001
    data=np.genfromtxt(O/'densities.csv',delimiter=',',names=True)
    arr=[]
    for col in data.dtype.names[1:]:
        f=data[col]
        scores,co=scan(f)
        k=scores.argmax()
        ph=np.angle((co[i,2]-1j*co[i,3])/(c[i,2]-1j*c[i,3]))
        arr.append([col,K[k],scores[i]/scores[k],np.hypot(*co[i,2:]),ph,obs[k]*sum(y),.5*abs(f-y/y.sum()).sum()])
    save('contrast','sample mode fraction amplitude phase_error data_gain TV',arr)
    save('observed','k gain',zip(K,obs))
def paths():
    d=np.load("graph.npz")
    P=csr_matrix((d['val'],d['col'],d['row']),shape=(len(d['log']),)*2)
    a=d['first'];res=[]
    for k in (A,B):
        u=np.exp(1j*k*d['log'])
        mass=a.copy();left=a*u.conj()
        rows,cols=P.nonzero()
        weights=P.data*a[rows]
        independent=np.sum(weights*u[cols]*u[rows].conj())/weights.sum()
        for t in range(10):
            z=left@u/mass.sum()
            res.append([k,t,mass.sum(),abs(z),np.angle(z),abs(independent)**t])
            mass=P.T@mass;left=P.T@left
        assert mass.sum()==0
    save('graph_coherence','k n survival coherence phase iid_proxy',res)
def dynamics():
    def gain(z,g,u):
        # Exact time-one cubic saturation after a kernel step.
        v=u*z
        return np.exp(g)*v/np.sqrt(1+(np.expm1(2*g)/g if g else 2)*abs(v)**2)
    out=[]
    for name,r in np.load('kernels.npz').items():
        z=np.exp(1j*B*np.log(r)).mean()
        threshold=-np.log(abs(z))
        for g in (0,.1,.5,1.0):
            p=.05+.0j;q=p*1j
            for _ in range(250):
                p=gain(z,g,p);q=gain(z,g,q)
            exact=np.sqrt(max(0,(np.exp(2*g)*abs(z)**2-1)/((np.expm1(2*g)/g if g else 2)*abs(z)**2)))
            out.append([name,g,abs(z),np.angle(z),threshold,abs(p),exact,np.angle(q/p)])
    save("gain","model growth modulus rotation threshold final asymptote phase_gap",out)
    acc=[]
    for key,v in np.load('population.npz').items():
        z=np.mean(np.exp(1j*B*v))
        acc.append([*key.split('_'),len(v),np.median(v),abs(z),np.angle(z)])
    save('tracks','pairing escape generation N logmedian resultant phase',acc)
def bound():
    arr=[]
    for r in (nom,1.90324,np.exp(2*np.pi/A)):
        # Maximize phi(x)-r^2 phi(2r^3 x) over x>=0. Include both endpoints.
        a=2*r**3
        x=P([0,1])
        crit=r*r*a*(a*x+7)*(1+x)**3-(x+7)*(1+a*x)**3
        def phi(u):return (u+4)/(1+u)**2
        cand=[0]+[z.real for z in crit.roots() if abs(z.imag)<1e-7 and z.real>0]
        D,p=max([(phi(u)-r*r*phi(a*u),u) for u in cand]+[(0,np.inf)])
        arr.append([r,r*r-1,p,D,4*(r*r-1)/D])
    save('bound','step elementary peak_at D necessary',arr)
if __name__=='__main__':electronic();paths();dynamics();bound()
