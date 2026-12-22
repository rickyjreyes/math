"""Construct kernels without reference to either fitted harmonic."""
from select_modes import O,I,save,K
from scipy.optimize import minimize_scalar
from scipy.sparse import csr_matrix
from scipy.signal import find_peaks
from fractions import Fraction
import numpy as np
import csv, sympy as sp
t,m,w,d=sp.symbols("t m w d", positive=True)
j=t**4/(m*w*t**3+d)
assert sp.simplify(sp.diff(j,t)/t-t*t*(m*w*t**3+4*d)/(m*w*t**3+d)**2)==0
# A repeated step for a single real mode. Exact V and a fixed-norm cubic flow cannot rotate phase.
z=sp.symbols('z',positive=True)
assert sp.simplify(sp.diff((z+4)/(z+1)**2,z)+(z+7)/(z+1)**3)==0
def graph():
    with (I/'Fe_lines.csv').open() as f:
        R=[{k:v.strip('="') for k,v in r.items()} for r in csv.DictReader(f) if r['sp_num']=='2' and r['Aki(s^-1)']]
    def level(r,a):
        return (float(r[('Ei' if a=='i' else 'Ek')+'(cm-1)']),r['J_'+a],r['term_'+a],r['conf_'+a])
    # Restrict to measured graph entries with reported rates. Preserve branches sharing a wavelength.
    R=[r for r in R if float(r['Aki(s^-1)'] or 0)>0]
    levels=sorted(set(level(r,s) for r in R for s in 'ik'))
    mp={k:i for i,k in enumerate(levels)}
    i=np.array([mp[level(r,'i')] for r in R])
    u=np.array([mp[level(r,'k')] for r in R])
    wn=np.array([float(r['wn(cm-1)']) for r in R])
    rates=np.array([float(r["Aki(s^-1)"]) for r in R])
    assert (u>i).all()
    L=len(levels);E=len(R)
    br=rates/np.bincount(u,rates)[u]
    arrival=csr_matrix((np.ones(E),(np.arange(E),i)),shape=(E,L))
    emit=csr_matrix((br,(u,np.arange(E))),shape=(L,E))
    P=(arrival@emit).tocsr()
    first=br/len(set(u))
    counts=[];x=first.copy()
    for n in range(L+1):
        counts.append([n,float(x.sum()),np.count_nonzero(x)])
        if not np.any(x):break
        x=P.T@x
    save('cascade','steps mass active',counts)
    np.savez('graph.npz',row=P.indptr,col=P.indices,val=P.data,log=np.log(wn),first=first)
    print('levels, lines, links, final',L,E,P.nnz,counts[-1])
def merger():
    # Binary NR cases from Scheel et al., arXiv:1206.3015 Table I and arXiv:1305.5991.
    q=np.array([1,2,3,4,6])
    f=np.array([.95162,.96124,.97128,.97792,.98547])
    kick=np.array([0,148,174,157,118])
    # One initial nonspinning step and equal-mass spin sensitivity.
    S=np.array([.95162,1-.036253,1-.073149])
    scenarios={'equal':np.array([2*f[0]]),'spin_bracket':2*S[1:]}
    eta=q/(1+q)**2
    r=2**(-1/5)*f*eta**(-.6)
    for esc in [50,150,200]:
        scenarios['escape'+str(esc)]=r[kick<esc]
    # Do not assume repeated equal parents. Backend for independent pairing simulation.
    np.savez('kernels.npz',**scenarios)
    # No spin feedback surrogate here. Beyond q=6 events are removed, never extrapolated.
    rng=np.random.default_rng(271828)
    tracks={}
    for kind in ('random','adjacent'):
        for esc in (50,200):
            masses=np.geomspace(1,6,65536)
            for generation in range(6):
                masses=np.sort(masses) if kind=='adjacent' else rng.permutation(masses)
                a,b=masses[:len(masses)//2*2].reshape(-1,2).T
                if not len(a):break
                Q=np.maximum(a,b)/np.minimum(a,b)
                keep=(Q<=6)&(np.interp(Q,q,kick)<esc)
                y=np.log((a*b)**.6/(a+b)**.2)
                tracks[f"{kind}_{esc}_{generation}"]=y
                masses=((a+b)*np.interp(Q,q,f))[keep]
    np.savez('population.npz',**tracks)
    # Forced renewal denominator for equal prior weights over each declared scenario.
    res=[]
    for name,r in scenarios.items():
        def loss(k):return abs(1-np.mean(np.exp(1j*k*np.log(r))))
        v=np.array([loss(k) for k in K])
        for j in find_peaks(-v)[0][:3]:
            o=minimize_scalar(loss,bounds=(K[j-1],K[j+1]),method='bounded',options={'xatol':1e-13})
            res.append([name,len(r),o.x,o.fun])
    save('renewal','model size local_k denominator',res)
if __name__=='__main__':
    graph();merger()

def shapes():
    # Inverse-size minimizers along one normalized three-dimensional Gaussian.
    from scipy.integrate import simpson
    from scipy.optimize import brentq
    r=np.linspace(0,12,2401)
    u=np.pi**(-1.5)*np.exp(-r*r)
    w=4*np.pi*r*r*u
    Q=simpson(w*u,x=r)
    W=w*(r*r-3)**2
    H=simpson(W,x=r);G=simpson(r*r*w,x=r)
    assert abs(H-3.75)<1e-11 and abs(G-1.5)<1e-11
    ans=[]
    for a2 in (1,10,100):
        for kap in (0,1,10,100,1000):
            def minim(M):
                def deriv(t):
                    z=M*t**3*u
                    return 4*H*t*t-2*a2*G+1.5*Q*M*t+kap*t*t*simpson(W*(z+4)/(z+1)**2,x=r)
                def E(t):
                    return H*t**4-a2*G*t*t+.5*M*Q*t**3+kap*t**4*simpson(W/(1+M*t**3*u),x=r)
                grid=np.r_[0,np.geomspace(1e-5,10,301)]
                v=np.array([deriv(t) for t in grid])
                roots=[brentq(deriv,grid[j],grid[j+1]) for j in np.flatnonzero(v[1:]*v[:-1]<0)]
                return min(roots,key=E),len(roots)
            a,n=minim(1);b,j=minim(2)
            ans.append([a2,kap,a,b,b/a,n,j])
    save('shapes','a2 kappa u v ratio roots1 roots2',ans)
if __name__=='__main__':shapes()
