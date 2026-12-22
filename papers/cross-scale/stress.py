"""Conditional backgrounds, remnant steps, finite-domain and PDE checks."""
from compare import *
from scipy.signal import lfilter
from scipy.linalg import eigvalsh
from scipy.stats import binomtest

# Retrospective incremental score at 9.7 after fitting the leading atomic mode.
# Rebuild the baseline in every draw. This is a binned diagnostic, distinct from PR11.
T=np.column_stack((np.ones_like(x),x-x.mean(),np.cos(A*x),np.sin(A*x)))
H=np.column_stack((np.cos(B*x),np.sin(B*x)))
def stat(Y):
    S=gaussian_filter1d(Y.astype(float),6,axis=1,mode='nearest')
    theta=np.zeros((len(Y),4))
    def hess(t,v):return np.einsum('bi,ij,ik->bjk',t,v,v,optimize=True)
    for _ in range(10):
        mu=S*np.exp(theta@T.T)
        delta=np.linalg.solve(hess(mu,T),((Y-mu)@T)[:,:,None])[:,:,0]
        theta+=delta
    assert abs(delta).max()<1e-6
    full=hess(mu,np.column_stack((T,H)))
    info=full[:,4:,4:]-full[:,4:,:4]@np.linalg.solve(full[:,:4,:4],full[:,:4,4:])
    r=(Y-mu)@H
    return np.sum(r*np.linalg.solve(info,r[:,:,None])[:,:,0],axis=1),mu
obs,m0=stat(y[None,:])
out=[]
for i,(sig,L) in enumerate([(0,.07),(.4,.035),(.4,.07),(.4,.14)]):
    rng=np.random.default_rng(20261222+i)
    rho=np.exp(-(x[1]-x[0])/L)
    vals=[]
    for _ in range(32):
        z=rng.normal(size=(256,len(x)))
        z[:,1:]*=np.sqrt(1-rho*rho)
        z=lfilter([1],[1,-rho],z,axis=1)
        yy=rng.poisson(m0*np.exp(sig*z-.5*sig*sig))
        vals.extend(stat(yy)[0])
    n=len(vals);hits=int(np.sum(np.array(vals)>=obs[0]))
    ci0=binomtest(hits,n).proportion_ci()
    out.append([sig,L,obs[0],n,hits,(1+hits)/(1+n),ci0.low,ci0.high])
rows('correlation','s L score N exceed p MC_lo MC_hi',out)

# Nonspinning GR inputs from arXiv:1206.3015 Table I.
def twin(q,f):
    eta=q/(1+q)**2
    return f*2**(-.2)*eta**(-.6)
out=[]
for q,f in zip([1,2,3,4,6],[.95162,.96124,.97128,.97792,.98547]):
    r=twin(q,f)
    out.append([q,f,r,tau/np.log(r),np.angle(np.exp(1j*B*np.log(r)))])
rows('mergers','mass_ratio retained step k wrapped_phase',out)
out=[]
for t in ('train','holdout'):
    obj=[r for r in events if split.get(r['commonName'])==t and r['M_final'] and r['M_total'] and r['source_class']=='BBH' and r['mass_1_source'] and r['mass_2_source']]
    R=np.array([2**(-.2)*float(r['M_final'])/float(r['M_chirp']) for r in obj])
    f=np.array([float(r['M_final'])/float(r['M_total']) for r in obj])
    for name,r in [('equalized',2*f),('twin',R)]:
        z0=np.mean(np.exp(1j*B*np.log(r)))
        out.append([t,name,len(r),*np.percentile(r,[10,50,90]),abs(z0),np.angle(z0),abs(z0)**5])
rows('coherence','sample rule n q10 median q90 modulus phase modulus5',out)
# Operating on log space is itself a hypothesis. K=1 sets length units.
def evolve(L,n,dt):
    q=tau*np.fft.fftfreq(n,L/n)
    growth=.32-(q*q-1)**2
    v=np.zeros(n,complex)
    v[np.abs(q)<=2.5]=.04*np.exp(1j*np.sin(3*q[np.abs(q)<=2.5]))
    v[np.argmin(abs(q-1))]+=.05
    u=np.fft.ifft(v,norm='forward')
    half=np.exp(.5*dt*growth)
    def linear(u):return np.fft.ifft(np.fft.fft(u)*half)
    for _ in range(round(60/dt)):
        u=linear(u);u=linear(u/np.sqrt(1+2*dt*abs(u)**2))
    power=abs(np.fft.fft(u,norm='forward'))**2
    return [L/tau,n,dt,int(np.argmax(power)),q[np.argmax(power)],power.max()/power.sum(),np.std(abs(u)**2)]
rows('pde','cycles N dt index k fraction intensity_sd',[evolve(tau*c,n,d) for c in (2.2,2.8,4.1) for n,d in ((64,.04),(128,.02),(256,.01))])
out=[]
for c in [2.2,2.8,4.1]:
    L=tau*c
    for bc,off,fac in [('periodic',0,2),('twist',.5,2),('hinged',1,1)]:
        k=np.pi*fac*(np.arange(24)+off)/L
        q=k[np.argmin((k*k-1)**2)]
        for n in (64,128,256):
            K=np.diag(np.full(n,2.))-np.eye(n,k=1)-np.eye(n,k=-1)
            if bc!='hinged':K[0,-1]=K[-1,0]=-1 if bc=='periodic' else 1
            K*=((n+int(bc=='hinged'))/L)**2
            lam=eigvalsh(K)
            pick=lam[np.argmin((lam-1)**2)]
            out.append([c,bc,n,q,np.sqrt(pick),abs(np.sqrt(pick)-q)])
rows('boundary','cycles boundary n continuum FD error',out)
assert max(v[-1] for v in out if v[2]==256)<.001
rows('spin','spin loss step k',[(s,f,2*(1-f),tau/np.log(2*(1-f))) for s,f in [(-.6,.036253),(0,.04838),(.6,.073149)]])
rows('transfer','model k gain',[(name,k,poisson(y,[k],base)[0]-poisson(y,[],base)[0]) for name,k in [('Fe',A),('equal',B),('pi',np.pi*B),('cubic',3*B),('double',2*B),('pi_NR',np.pi*NR)]])
rows('windows','sample cycles n k_lo k_hi',[(name,L*k/tau,n,tau/L*np.sqrt((n*n+(n-1)**2)/2),tau/L*np.sqrt((n*n+(n+1)**2)/2)) for name,L,k in [('Fe',F['delta_ell'],A),('GW',G['training_ell_max']-G['training_ell_min'],B)] for n in [round(L*k/tau)]])
# Angular selection diagnostic for the auxiliary scale-invariant radial model.
j,z=sp.symbols('j z',real=True)
poly=(sp.Rational(3,4)-j-z**2)**2+4*z**2
assert sp.expand(poly).coeff(z,2)==2*j+sp.Rational(5,2)
print("Required difference in angular Casimirs at unit slopes",A*A-B*B)
