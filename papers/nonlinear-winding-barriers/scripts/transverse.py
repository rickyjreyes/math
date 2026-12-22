"""Test symmetry breaking of an approximate path in complex 2D and 3D coefficient spaces."""
import numpy as np
from validate import write
from math import pi

def run(d, n, count, dt, sign):
    # Keep x frequencies through n, transverse through 1. Exact quartic quadrature.
    size=(4*n+1,)+(5,)*(d-1)
    axes=[np.arange(-n,n+1)]+[np.arange(-1,2)]*(d-1)
    ks=np.stack(np.meshgrid(*axes,indexing='ij'),-1).reshape(-1,d)
    ix=(slice(None),)+tuple(ks.T % np.array(size)[:,None])
    q=(ks[:,0]**2+4*(ks[:,1:]**2).sum(axis=1)-1)**2
    pure=(ks[:,1:]==0).all(axis=1)
    y=np.linspace(0,1,count)
    t=pi*y[:,None]/2
    z=(np.cos(t)*((ks[:,0]==1)&pure)+np.sin(t)*((ks[:,0]==-1)&pure))
    z=(z/np.sqrt(1+.5*np.sin(2*t)**2)).astype(complex)
    noise=np.random.default_rng(20261221+d).normal(size=(2,len(q)))
    a=(noise[0]+1j*noise[1])/(1+q)
    a[pure]=0
    z+=sign*.06*np.sin(2*t)*a/np.linalg.norm(a)
    z[0]=pure&(ks[:,0]==1)
    z[-1]=pure&(ks[:,0]==-1)
    dims=tuple(range(1,d+1))
    def values(z):
        b=np.zeros((len(z),)+size,complex)
        b[ix]=z
        u=np.fft.ifftn(b,axes=dims,norm='forward')
        r=np.abs(u)**2-1
        g=q*z+np.fft.fftn(r*u,axes=dims,norm='forward')[ix]
        return g,(q*abs(z)**2).sum(axis=1)+.5*(r*r).mean(axis=dims)
    for i in range(1000):
        old=z.copy()
        g,_=values(z)
        z[1:-1]-=dt*g[1:-1]/(1+dt*q)
        arc=np.r_[0,np.cumsum(np.linalg.norm(np.diff(z,axis=0),axis=1))]
        tar=y*arc[-1]
        j=np.clip(np.searchsorted(arc,tar)-1,0,len(arc)-2)
        z=z[j]+((tar-arc[j])/(arc[j+1]-arc[j]))[:,None]*(z[j+1]-z[j])
        z[0]=old[0]; z[-1]=old[-1]
        if abs(z-old).max()<1e-10: break
    g,e=values(z)
    t=z[2:]-z[:-2]
    t/=np.linalg.norm(t,axis=1)[:,None]
    normal=g[1:-1]-t*(g[1:-1]*t.conj()).sum(axis=1,keepdims=True).real
    return (d,n,count,dt,sign,e.max(),np.linalg.norm(g[e.argmax()]),
            np.linalg.norm(normal,axis=1).max(),np.linalg.norm(z[:,~pure],axis=1).max(),
            np.max(abs(z-old)),i+1)
if __name__=='__main__':
    rows=[]
    for d in [2,3]:
        for n,count,dt in [(3,17,.08),(5,33,.04)]:
            for sign in [-1,1]:
                row=run(d,n,count,dt,sign)
                print(row,flush=True)
                rows.append(row)
    write('transverse','d cutoff images dt sign peak saddle_residual normal transverse change iterations',rows)
