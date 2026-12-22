"""Conservative rational bounds on D, conditional on a proposed step interval."""
from fractions import Fraction as F
def phi(x):return (x+4)/(1+x)**2
def certify(lo,hi,limit):
    # Monotonicity of phi bounds all x in [0,2] and the semi-infinite tail.
    N=1000
    upper=max(phi(F(2)),max(phi(F(j,N))-lo**2*phi(2*hi**3*F(j+1,N)) for j in range(2*N)))
    lower=4*(lo**2-1)/upper
    assert lower>limit
    return float(upper),float(lower)
if __name__=='__main__':
    for r in ('1.911237','1.903240','1.222100'):
        print(r,certify(F(r),F(r)+F(1,10**6),0))
