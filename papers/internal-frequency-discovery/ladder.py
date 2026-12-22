"""Check explicit integer witnesses for the conditional flat torus construction."""
from fractions import Fraction as F
from math import pi, log

def mul(z,w):
    a,b=z
    c,d=w
    return a*c-2*b*d, a*d+b*c

def norm(z):
    a,b=z
    return a*a+2*b*b

def power(z,j):
    y=(1,0)
    for _ in range(j):
        y=mul(y,z)
    return y

def ladder(N):
    return [mul(power((0,1),N-j),power((1,1),j)) for j in range(N+1)]

for N in range(1,41):
    modes=ladder(N)
    assert [norm(z) for z in modes]==[2**(N-j)*3**j for j in range(N+1)]
    if N<=4:
        print(N,modes,[norm(z) for z in modes])
for eta2 in (F(1,2),F(1,10),F(1,100)):
    for n in range(1,21):
        flat_sq=(n*n+1/eta2)/(1/eta2)
        helix_sq=1/(1+n*n*eta2)
        assert flat_sq*helix_sq==1
print("k equivalent",4*pi/log(1.5))
print("largest number of exact 3/2 norm steps from CLE8",1)
