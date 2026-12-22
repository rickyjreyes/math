"""Find a finite competitor and verify its energy entirely in integer arithmetic."""
import itertools, json
from fractions import Fraction as F
from collections import defaultdict
import numpy as np
from scipy.optimize import minimize
from validate import res, write

def search(N,sparse=False):
    k=list(itertools.product(range(-N,N+1),repeat=3))
    if sparse: k=[(i,j,l) for i,j,l in k if i*i+4*j*j+4*l*l<=9]
    Q=np.array([(x*x+4*y*y+4*z*z-1)**2 for x,y,z in k])
    m=4*N+1
    ix=tuple(np.array(k).T % m)
    w=1/np.sqrt(1+Q)
    def project(z): return z-w*(z@w)/(w@w)
    def f(z):
        c=project(z)*w
        g=np.zeros((m,)*3,dtype=complex);g[ix]=c
        u=np.fft.ifftn(g,norm='forward')
        h=abs(u)**2-1
        return Q@(c*c)+.5*np.mean(h*h),2*project(w*(Q*c+np.fft.fftn(u*h,norm='forward')[ix].real))
    start=np.array([1. if p==(1,0,0) else 0. for p in k])
    opt=minimize(f,start,jac=True,method='L-BFGS-B',options={'ftol':1e-15,'gtol':1e-11})
    den=10000 if sparse else 10**8
    c=[round(float(v)*den) for v in w*project(opt.x)]
    c[k.index((1,0,0))]-=sum(c)
    return {p:v for p,v in zip(k,c) if v},den,opt
def exact(c,D):
    assert sum(c.values())==0
    h=defaultdict(int); h[0,0,0]=-D**2
    T=0
    for (i,j,k),a in c.items():
        T+=(i*i+4*j*j+4*k*k-1)**2*a*a
        for (p,q,r),b in c.items(): h[i-p,j-q,k-r]+=a*b
    return F(T,D**2)+F(sum(x*x for x in h.values()),2*D**4)
def check():
    w=json.loads((res/'competitor.json').read_text())
    c={tuple(x[:3]):x[3] for x in w['coefficients']}
    val=exact(c,w['denominator'])
    assert str(val)==w['exact'] and val < F(33,200)
    return val
if __name__=='__main__':
    rows=[]
    for N in (1,2,3,4,5):
        c,D,o=search(N);value=exact(c,D)
        rows.append((N,len(c),float(value),o.nit,o.success))
        if N==4:
            (res/'competitor.json').write_text(json.dumps(dict(denominator=D,coefficients=[[*p,v] for p,v in c.items()],exact=str(value)),indent=1)+'\n')
    write('competitors','cutoff count energy iterations converged',rows)
    c,D,o=search(3,True)
    value=exact(c,D)
    (res/'small.json').write_text(json.dumps(dict(denominator=D,coefficients=[[*p,v] for p,v in c.items()],exact=str(value)))+'\n')
    print(rows,check(),value)
