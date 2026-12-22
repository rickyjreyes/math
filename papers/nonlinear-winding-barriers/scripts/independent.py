"""Conforming 1-D and mixed 3-D FE checks, and a second grid for 3-D nodal costs."""
import ast, types, sys, hashlib
import numpy as np
from math import pi
from scipy.optimize import minimize
from scipy.sparse.linalg import cg
from validate import write, root, res, zero_min, build, pack, unpack

def tetra_ops():
    s=(root/'wct-fem/src/wct_fem/tetra.py').read_text().rstrip()+'\n'
    assert hashlib.sha256(s.encode()).hexdigest()=='e83f514dd695a54da2ca580f2efe873bc0d9dc01ee59200a4ce2d6ce0ca7351b'
    # Only use mesh and assembly definitions. Exclude unrelated artifact imports.
    tree=ast.parse(s)
    names={'TetMesh','Domain3D','structured_box_tetrahedra','tetra_element_matrices',
           'assemble_tetra_matrices','periodic_3d_mapping','condense_periodic_3d'}
    tree.body=[v for v in tree.body if (isinstance(v,(ast.ImportFrom,ast.Import))
        and not getattr(v,'level',0)) or getattr(v,'name',None) in names]
    mod=types.ModuleType('tri_ops')
    sys.modules['tri_ops']=mod
    exec(compile(tree,'tetra.py','exec'),mod.__dict__)
    return mod

def three():
    mod=tetra_ops()
    rows=[]
    for n in [6,8,12,16,20]:
        d=mod.Domain3D(n,n,n,2*pi,pi,pi)
        K,M=[mod.condense_periodic_3d(v,d) for v in mod.assemble_tetra_matrices(
            mod.structured_box_tetrahedra(d))]
        shape=(n,)*3; V=2*pi**3
        u=np.broadcast_to(np.exp(2j*pi*np.arange(n)/n)[:,None,None],shape)
        # Native matrix action with iterative mass solve, then diagonalize
        # the assembled translation-invariant matrices to precondition minimization.
        def val(z):
            r=(M-K)@z.ravel()
            a,info=cg(M,r,rtol=1e-12)
            assert info==0
            return np.vdot(r,a).real/V+.5*np.mean((abs(z)**2-1)**2)
        def matrix_spectrum(mat):
            return np.fft.fftn(mat[:,[0]].toarray().reshape(shape)).real
        m=matrix_spectrum(M); k=matrix_spectrum(K)
        assert m.min()>0
        q=(m-k)**2/m*n**3/V
        w=(1+q)**(-.5)
        def pr(z):return z-w*(np.sum(w*z)/np.sum(w*w))
        def fg(y):
            c=w*pr(unpack(y,shape))
            a=np.fft.ifftn(c,norm='forward')
            h=abs(a)**2-1
            g=2*pr(w*(q*c+np.fft.fftn(a*h,norm='forward')))
            return (q*abs(c)**2).sum()+.5*np.mean(h**2),pack(g)
        out=minimize(fg,pack(np.fft.fftn(u,norm='forward')/w),jac=True,
                     method='L-BFGS-B',options={'gtol':1e-10,'ftol':1e-15,'maxiter':1000})
        z=np.fft.ifftn(w*pr(unpack(out.x,shape)),norm='forward')
        assert abs(val(z)-out.fun)<1e-9
        rows.append((n,val(u),val(u.real),val(z),abs(z.flat[0]),np.linalg.norm(out.jac),out.success))
    write('tetra','n ground midpoint node zero residual converged',rows)

def one():
    rows=[]
    for n in [8,16,32,64,128]:
        h=2*pi/n
        x,w=np.polynomial.legendre.leggauss(7)
        t=(x+1)/2
        basis=np.array([1-3*t*t+2*t**3,h*(t-2*t*t+t**3),3*t*t-2*t**3,h*(-t*t+t**3)])
        dd=np.array([-6+12*t,h*(-4+6*t),6-12*t,h*(-2+6*t)])/h**2
        z=np.exp(1j*h*np.arange(n))
        y=np.column_stack([z,1j*z,np.roll(z,-1),1j*np.roll(z,-1)])
        def val(Y):
            f=Y@basis
            return ((abs(Y@dd+f)**2+.5*(abs(f)**2-1)**2)@(w/2)).mean()
        rows.append((n,val(y),val(y.real),val(2*y.real/np.sqrt(3))))
    write('hermite','n ground midpoint optimized',rows)
if __name__=='__main__':
    one();three()
    write('fine3','n delta scaled_energy absolute_energy residual zero iterations converged',
          [(n,d,*zero_min(n,3,d,1,'hole')) for n in (25,33,41) for d in (1.,.5,.125)])
