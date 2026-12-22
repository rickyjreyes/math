"""Restricted active-space Fe+ calculation in atomic units. No catalogue imports."""
import itertools as it, math, functools
import numpy as np
from scipy.linalg import eigh_tridiagonal,eigh
from scipy import sparse
from scipy.constants import alpha,physical_constants
from sympy.physics.wigner import wigner_3j
from collections import defaultdict
from pathlib import Path
import csv
out=Path('results');out.mkdir(exist_ok=True)
cm=physical_constants['Hartree energy'][0]/(physical_constants['Planck constant'][0]*physical_constants['speed of light in vacuum'][0]*100)
core={(1,0):2,(2,0):2,(2,1):6,(3,0):2,(3,1):6}
d=(3,2)
active=[d,(4,0),(4,1),(4,2),(5,0),(5,1)]
def save(name,header,rows):
    with (out/(name+'.csv')).open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n');w.writerow(header.split());w.writerows(rows)
def radial(h):
    r=np.arange(h,80,h)
    def coul(f,k=0):
        return h*((f*r**k).cumsum()/r**(k+1)+r**k*((f/r**(k+1))[::-1].cumsum()[::-1]-f/r**(k+1)))
    def field(density):
        return -26/r+coul(density)-(3*density/(4*np.pi**2*r**2))**(1/3)
    off=np.full(len(r)-1,-.5/h**2)
    def solve(V,orb):
        U={};E={}
        for l in set(z[1] for z in orb):
            nmax=max(n for n,m in orb if m==l)
            e,u=eigh_tridiagonal(1/h**2+V+l*(l+1)/(2*r*r),off,select='i',select_range=(0,nmax-l-1))
            for n in range(l+1,nmax+1):
                U[n,l]=u[:,n-l-1]/np.sqrt(h); E[n,l]=e[n-l-1]
        return U,E
    V=-(2+24*np.exp(-r))/r
    for i in range(250):
        U,_=solve(V,list(core)+[d])
        C=sum(w*U[z]**2 for z,w in core.items())
        W=field(C+6*U[d]**2)
        err=np.max(abs(V-W))
        V=.73*V+.27*W
        if err<1e-8:break
    assert err<1e-8
    U,E=solve(V,active)
    # Core-only direct and local exchange field. Restore the active repulsion explicitly.
    VC=field(C)
    def integral(a,b,w):return h*np.sum(U[a]*U[b]*w)
    @functools.lru_cache(None)
    def F(a,b,c,e,k):return integral(a,c,coul(U[b]*U[e],k))
    def one(a,b):return (E[a] if a==b else 0)+integral(a,b,VC-V)
    def so(a,b):return .5*alpha**2*integral(a,b,np.gradient(V,h)/r)
    def dip(a,b):return integral(a,b,r)
    @functools.lru_cache(None)
    def exchange(a,b):
        # Replace local core exchange by the Slater determinant Fock contraction.
        l=a[1]
        val=integral(a,b,-26/r+coul(C)-VC)
        for c in core:
            j=c[1]
            for k in range(abs(l-j),l+j+1):
                val-=(2*j+1)*float(wigner_3j(l,k,j,0,0,0))**2*F(a,c,c,b,k)
        return val
    return one,so,F,dip,E,err,exchange

@functools.lru_cache(None)
def ang(l,m,k,q,j,n):
    if m!=q+n or (l+j+k)%2 or k>l+j or k<abs(l-j):return 0.
    return (-1)**m*np.sqrt((2*l+1)*(2*j+1))*float(wigner_3j(l,k,j,0,0,0)*wigner_3j(l,k,j,-m,q,n))

orb=[(a,m,s) for a in active for m in range(-a[1],a[1]+1) for s in (-1,1)]
N=len(orb)
pairs=list(it.combinations(range(N),2))
idx={v:i for i,v in enumerate(pairs)}
def matrices(h):
    one,so,F,dip,E,err,exchange=radial(h)
    H,S,D,J,Z=np.zeros((5,N,N))
    for i,(a,m,s) in enumerate(orb):
        l=a[1]
        for j,(b,n,t) in enumerate(orb):
            if s==t:D[i,j]=dip(a,b)*ang(l,m,1,0,b[1],n)
            if l!=b[1]:continue
            if s==t and m==n:
                H[i,j]=one(a,b);Z[i,j]=exchange(a,b)
                if l:S[i,j]=so(a,b)*m*s/2
            elif s==-t and 2*m+s==2*n+t:
                S[i,j]=so(a,b)*.5*np.sqrt(l*(l+1)-m*n)
            if a==b and 2*m+s==2*n+t+2:
                if m==n:J[i,j]=1
                elif s==t:J[i,j]=np.sqrt(l*(l+1)-m*n)
    def raw(i,j,k,p):
        (a,m,s),(b,n,t),(c,u,v),(e,w,z)=[orb[o] for o in (i,j,k,p)]
        if s!=v or t!=z or m+n!=u+w:return 0.
        q=m-u
        return sum((-1)**q*ang(a[1],m,L,q,c[1],u)*ang(b[1],n,L,-q,e[1],w)*F(a,b,c,e,L)
                   for L in range(abs(q),min(a[1]+c[1],b[1]+e[1])+1))
    G=np.zeros((len(pairs),)*2)
    for a,(i,j) in enumerate(pairs):
        for b,(k,p) in enumerate(pairs[:a+1]):
            G[a,b]=G[b,a]=raw(i,j,k,p)-raw(i,j,p,k)
    assert max(abs(M-M.T).max() for M in (S,H,D))<1e-8
    return H,S,D,J,G,E,err,Z
def basis(twoM):
    configs=list(it.combinations(range(10),7))+[c+(z,) for c in it.combinations(range(10),6) for z in range(10,N)]
    configs += [c+(a,b) for c in it.combinations(range(10),5) for a,b in it.combinations(range(10,18),2) if a<12]
    return [c for c in configs if sum(2*orb[i][1]+orb[i][2] for i in c)==twoM]
det=basis(1);raised=basis(3)
def lift(left,right,rank):
    # Signs of removing one orbital or an ordered orbital pair.
    def groups(dets):
        g=defaultdict(list)
        for i,c in enumerate(dets):
            for p in it.combinations(range(7),rank):
                a=tuple(c[j] for j in p)
                g[tuple(z for z in c if z not in a)].append((i,a[0] if rank==1 else idx[a],(-1)**(sum(p)-rank+1)))
        return g
    L=groups(left);R=groups(right)
    arr=np.array([(i,j,a,b,u*v) for c in L.keys()&R.keys() for i,a,u in L[c] for j,b,v in R[c]]).T
    i,j,a,b,s=arr
    return lambda w:sparse.coo_matrix((w[a,b]*s,(i,j)),shape=(len(left),len(right))).toarray()
one=lift(det,det,1);two=lift(det,det,2);raiseop=lift(raised,det,1)
def spectrum(h):
    H,S,D,J,G,E,err,Z=matrices(h)
    Z=one(Z)
    H=one(H)+two(G);S=one(S);D=one(D);J=raiseop(J);J=J.T@J+.75*np.eye(len(det))
    assert np.max(abs((H+S)@J-J@(H+S)))<1e-7
    cf=np.array([(active.index(orb[c[-1]][0])+(6 if c[-2]>=10 else 0)) for c in det])
    parity=np.array([active[c%6][1]%2 for c in cf])
    print("grid",h,len(det),"SCF",err,[(z,round(E[z],5)) for z in active],flush=True)
    checks=[]
    for variant in ['minimal','expanded','noSO','noMix','two','fock']:
        mat=H+(0 if variant=='noSO' else S)
        if variant=='fock':mat=mat+Z
        if variant=='noMix':mat=mat*(cf[:,None]==cf[None,:])
        # noSO has exact degeneracies. A commuting J^2 split resolves the basis.
        def channel(t):
            m=np.flatnonzero((parity==t)&(cf <= (2 if variant=='minimal' else 9 if variant in ('two','fock') else 5)))
            op=mat[np.ix_(m,m)];j2=J[np.ix_(m,m)]
            e,u=eigh(op+1e-8*j2)
            jj=np.sum(u*(j2@u),axis=0)
            jp=np.sqrt(jj+.25)-.5
            assert abs(jp-.5-np.round(jp-.5)).max()<1e-4
            return m,e-1e-8*jj,u,np.round(jp-.5).astype(int)
        a,x,U,j=channel(0);b,y,V,k=channel(1)
        T=U.T@D[np.ix_(a,b)]@V
        gap=(y[None,:]-x[:,None])*cm
        i,l=np.where((np.abs(j[:,None]-k[None,:])<=1)&(abs(gap)>1e-6))
        @functools.lru_cache(None)
        def factor(m,n):
            return float(wigner_3j((2*int(m)+1)*half,1,(2*int(n)+1)*half,-half,0,half))**2
        from sympy import Rational
        half=Rational(1,2)
        strength=T[i,l]**2/np.array([factor(m,n) for m,n in zip(j[i],k[l])])
        g=abs(gap[i,l]);ju=np.where(gap[i,l]>0,k[l],j[i])
        rates=(g/cm)**3*strength/(2*ju+2)
        tag=variant+str(1000*h).removesuffix(".0")
        if variant in ('two','fock'):
            z0=min(x.min(),y.min())
            save("levels"+tag,'parity energy twice_J dominant weight',[
                [par,(e-z0)*cm,2*int(lab)+1,int(np.argmax(prob)),max(prob)]
                for par,(ids,ens,vec,js) in enumerate(((a,x,U,j),(b,y,V,k))) for e,wave,lab in zip(ens,vec.T,js)
                for prob in [np.bincount(cf[ids],wave**2)]])
        save(tag,'gap strength rate upper2J',zip(g,strength,rates,2*ju+1))
        checks.append([tag,len(x),len(y),g.size,np.min(g),np.median(g),np.max(g),np.sum(strength),err])
    return checks
if __name__=="__main__":
    save("convergence","model even odd pairs min median max dipole_sum scf",sum([spectrum(h) for h in (.02,.01,.005,.0025)],[]))
