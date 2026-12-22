"""Deterministic fixed-box checks. All energies are per V delta^2 / beta."""
import os, sys, csv, hashlib, types, importlib, platform
from pathlib import Path
import numpy as np
import scipy
from scipy.optimize import minimize
from scipy.integrate import quad
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import splu
from scipy.special import expit
from numpy.fft import fftn, ifftn
from math import pi

root = Path(os.environ.get('WCT_SRC','../../../deps')).resolve()
res = Path('results')
res.mkdir(exist_ok=True)
def get(repo, package, name, checksum):
    path = root/repo/'src'/package
    file = path/(name+'.py')
    data = file.read_text().rstrip()+'\n'
    assert hashlib.sha256(data.encode()).hexdigest()==checksum, file
    if package not in sys.modules:
        mod = types.ModuleType(package)
        mod.__path__ = [str(path)]
        sys.modules[package] = mod
    return importlib.import_module(package+'.'+name)
sp = get('wct-pde','wct_pde','spectral_nd','8046041cb7a63a2b8265d92bb376d20e38cf292087c6956b38f37d2f12debcf5')
mesh = get('wct-fem','wct_fem','mesh','0e4e827902b2f7c5a7fe1c65779f34388315db6056419af4bef3ac5b6cf0e10b')
asm = get('wct-fem','wct_fem','assembly','12fa87f2b070cd503b30b0b1d8c5885c25ad34a1f147a9a91133a7f325cafe0b')
def write(name,header,rows):
    with open(res/(name+'.csv'),'w',newline='') as f:
        w = csv.writer(f,lineterminator='\n')
        w.writerow(header.split())
        w.writerows(rows)
def pack(z):
    return np.r_[z.real.ravel(),z.imag.ravel()]
def unpack(x,shape):
    a,b=np.split(x,2)
    return (a+1j*b).reshape(shape)
def norm(z):
    return np.sqrt(np.mean(np.abs(z)**2))
def build(n,d,L=1):
    # lengths in multiples of 2 pi. Transverse fundamental is 2.
    lens=[2*pi*L]+[pi]*(d-1)
    shape=(n,)*d
    _,k2=sp.spectral_mesh(shape,lens)
    x=2*pi*L*np.arange(n)/n
    u=np.broadcast_to(np.exp(1j*x.reshape((n,)+(1,)*(d-1))),shape)
    return u,(k2-1)**2,lens
def energy(u,sym,delta):
    z=fftn(u,norm='forward')
    return np.sum(sym*abs(z)**2)/delta+np.mean((abs(u)**2-1)**2)/2
def run_spectral():
    rows=[]; flow=[]; nodal=[]; check=[]
    for d,ns in [(1,[17,33,65]),(2,[13,25,49]),(3,[9,15,23])]:
        for n in ns:
            u,sym,lens=build(n,d)
            v=u.real
            # factor two is due to wct-pde real energy normalization
            realE=sp.energy_scalar_nd(v,r=0,a=2,b=1,beta=1,lengths=lens)
            err=abs(2*realE/np.prod(lens)+.5-energy(v,sym,1.))
            e0=energy(u,sym,1)
            ep=max(abs(energy((1-s)*u+s*u.conj(),sym,1)-3*(s*(1-s))**2)
                   for s in np.linspace(0,1,21))
            rows.append((d,n,e0,ep,err))
            for seed in ['odd','hole']:
                ans=zero_min(n,d,1.,1,seed)
                nodal.append((d,n,1.,1,seed,*ans))
        n=ns[1]
        u,sym,_=build(n,d)
        phase=sum(.09*np.sin(2*pi*j/n) for j in np.indices(u.shape))
        u0=u*(1.06+phase)*np.exp(1j*phase)
        def evolve(steps):
            dt=.5/steps
            damp=np.exp((1-sym)*dt/2)
            v=u0.copy()
            low=abs(v).min(); inc=0; last=energy(v,sym,1)
            drift=0.; jumps=0.
            for _ in range(steps):
                v=ifftn(fftn(v)*damp)
                v/=np.sqrt(1+2*dt*abs(v)**2)
                v=ifftn(fftn(v)*damp)
                low=min(low,abs(v).min())
                e=energy(v,sym,1); inc=max(inc,e-last); last=e
                for j in range(d):
                    dz=np.angle(np.roll(v,-1,j)*v.conj())
                    jumps=max(jumps,abs(dz).max())
                    drift=max(drift,abs(dz.sum(axis=j)/(2*pi)-int(j==0)).max())
            return v,low,inc,last,drift,jumps
        ref=evolve(512)[0]
        for m in [8,16,32,64,128]:
            v,*data=evolve(m)
            flow.append((d,n,m,norm(v-ref),energy(u0,sym,1),*data))
        # Pure wave for the sharp logistic envelope.
        gap=sym[sym>1e-10].min()
        for delta in [.25,0,-.25]:
            a=.71; dt=.0005
            for _ in range(2000):
                a*=np.exp(delta*dt/2)
                a/=np.sqrt(1+2*dt*a*a)
                a*=np.exp(delta*dt/2)
            exact=1/(1/.71**2+2) if delta==0 else 1/(np.exp(-2*delta)/.71**2-np.expm1(-2*delta)/delta)
            check.append((d,delta,a*a,exact,abs(a*a-exact),gap))
    write('spectral','d n ground_error segment_error real_factor_error',rows)
    write('flow','d n steps rms_error initial min_modulus max_increase final winding_error max_edge_rad',flow)
    write('logistic','d delta intensity exact error gap',check)
    for L in [1,2,4,8,16]:
        for seed in ['odd','hole']:
            nodal.append((1,64*L+1,1.,L,seed,*zero_min(64*L+1,1,1.,L,seed)))
    for delta in [1.,.5,.25,.125,.0625,.03125,.015625]:
        nodal.append((1,65,delta,1,'odd',*zero_min(65,1,delta,1,'odd')))
    write('nodes','d n delta L seed scaled_energy absolute_energy residual zero iterations converged',nodal)

def zero_min(n,d,delta,L,seed):
    # Rank-one projection in whitened Fourier coordinates enforces u(0)=0.
    u,sym,lens=build(n,d,L)
    w=(1+sym/delta)**(-.5)
    def proj(y):
        return y-w*(w*y).sum()/(w*w).sum()
    if seed=='odd':
        z=(u-u.conj())/np.sqrt(3)
    else:
        dist=sum((np.minimum(j,n-j)*ll/n)**2 for j,ll in zip(np.indices(u.shape),lens))
        z=u*(1-np.exp(-dist/2))
    def objective(x):
        c=w*proj(unpack(x,u.shape)); v=ifftn(c,norm='forward')
        h=abs(v)**2-1
        e=(sym*abs(c)**2).sum()/delta+np.mean(h*h)/2
        g=2*proj(w*(sym*c/delta+fftn(h*v,norm='forward')))
        return e,pack(g)
    x0=pack(fftn(z,norm='forward')/w)
    a=minimize(objective,x0,jac=True,method='L-BFGS-B',
               options={'ftol':1e-15,'gtol':1e-10,'maxiter':1500})
    zero=abs((w*proj(unpack(a.x,u.shape))).sum())
    return a.fun,a.fun*np.prod(lens)*delta**2,np.linalg.norm(a.jac),zero,a.nit,a.success

def fem_check():
    rows=[]
    for n in [8,16,32,64,96]:
        m=mesh.structured_unit_square(n)
        xy=m.nodes*[2*pi,pi]
        K,M=asm.assemble_matrices(mesh.TriMesh(xy,m.elements,m.boundary))
        i,j=np.indices((n+1,n+1))
        ids=((i%n)*n+j%n).ravel()
        P=coo_matrix((np.ones(ids.size),(np.arange(ids.size),ids)),shape=(len(ids),n*n)).tocsr()
        K=P.T@K@P; M=P.T@M@P
        lu=splu(M.tocsc())
        u=np.repeat(np.exp(2j*pi*np.arange(n)/n),n)
        def val(v):
            z=(M-K)@v
            q=(z.real@lu.solve(z.real)+z.imag@lu.solve(z.imag))/(2*pi*pi)
            return q+.5*np.mean((abs(v)**2-1)**2)
        rows.append((n,val(u),val(u.real),val(2*u.real/np.sqrt(3)),
                     abs(val(u.real)-3/16),abs(val(2*u.real/np.sqrt(3))-1/6)))
    write('fem','n ground midpoint optimized midpoint_error optimized_error',rows)

def radial():
    # Smooth flat cutoff h(t) from 0 to 1. r = exp(-R*t), d=4, |q|=1.
    rows=[]
    for R in [2,4,8,16,32,64,128,256]:
        def density(t):
            if t<=0 or t>=1: return 0.
            u=1-t
            h=expit(1/u-1/t)
            a=u**(-2)+t**(-2)
            hp=h*(1-h)*a
            hpp=h*(1-h)*((1-2*h)*a*a+2/u**3-2/t**3)
            r=np.exp(-R*t)
            return 2*pi*pi*R*((hpp/R**2-2*hp/R)**2+r*r*(hp/R)**2+
                             .5*r**4*((1-h)**2-1)**2)
        e,err=quad(density,0,1,epsabs=1e-11,epsrel=1e-11,limit=200)
        e+=.25*pi*pi*np.exp(-4*R)
        rows.append((R,e,R*e,err))
    write('capacity4','log_ratio excess product quadrature_error',rows)

def string(n,N,delta,dt=.025,iters=2400):
    # Simplified string, real Fourier coefficients (reflection-conjugation symmetry).
    # Full nonlinearity sampled on an oversampled grid. Endpoints pinned.
    k=np.arange(-n,n+1); q=(k*k-1.)**2/delta
    x=2*pi*np.arange(4*n+1)/(4*n+1)
    W=np.exp(1j*np.outer(k,x))
    t=np.linspace(0,pi/2,N)
    z=(np.outer(np.cos(t),k==1)+np.outer(np.sin(t),k==-1))
    z/=np.sqrt(1+.5*np.sin(2*t)**2)[:,None]
    def grad(z):
        v=z@W
        g=(((abs(v)**2-1)*v)@W.conj().T/W.shape[1]).real
        return g+q*z
    for i in range(iters):
        old=z.copy()
        z[1:-1]-=dt*grad(z[1:-1])/(1+dt*q)
        arc=np.r_[0,np.cumsum(np.linalg.norm(np.diff(z,axis=0),axis=1))]
        z=np.array([np.interp(t*2/pi*arc[-1],arc,c) for c in z.T]).T
        if np.max(abs(z-old))<1.e-12: break
    E=(z*z*q).sum(axis=1)+.5*((abs(z@W)**2-1)**2).mean(axis=1)
    mid=N//2
    tangent=z[2:]-z[:-2]; tangent/=np.linalg.norm(tangent,axis=1)[:,None]
    g=grad(z[1:-1])
    perp=g-tangent*np.sum(tangent*g,axis=1)[:,None]
    return [n,N,delta,dt,E.max(),(1/6-E.max())/delta,np.linalg.norm(grad(z[[mid]])),np.linalg.norm(perp,axis=1).max(),i+1],E,z
def run_string():
    rows=[]
    for d in [1.,.5,.25,.125,.0625,.03125,.015625]:
        for n,N,dt in [(5,31,.04),(9,61,.02),(13,121,.01)]:
            r,e,z=string(n,N,d,dt)
            rows.append(r)
            if d==1 and N==121:
                write('path','arc energy plus minus third',zip(np.linspace(0,1,N),e,z[:,n+1],z[:,n-1],z[:,n+3]))
    write('string','cutoff images delta dt max_energy slope saddle_gradient max_normal_gradient iterations',rows)
if __name__=='__main__':
    print(platform.python_version(),np.__version__,scipy.__version__,flush=True)
    radial(); print('capacity done',flush=True)
    run_spectral(); print('spectral done',flush=True)
    fem_check(); print('fem done',flush=True)
    run_string(); print('string done',flush=True)
