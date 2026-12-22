"""Python 3, SymPy 1.14. Independent eliminations before empirical comparisons."""
import math
import sympy as s
x, u, a, b, c, n, h, t, spin = s.symbols('x u a b c n h t spin', positive=True)
assert s.factor((1+3*x+x**2)*(1+x)-1)==x*(x+2)**2
assert s.solve(x/(2*spin+x)-1/(2*spin+1),x)==[1]
assert s.solve(x/(2*spin+x)-2*spin/(2*spin+1),x)==[4*spin**2]
def F(j):
    return 1+u*j**2
assert s.expand(F(n-h)*F(n+h)-F(n)**2-u*h*h*(2+u*(h*h-2*n*n)))==0
U=2/(2*n*n-h*h)
assert s.cancel((F(n)/F(n-h)).subs(u,U)-(2*n+h)/(2*n-h))==0
A,B=b**2-a**2,c**2-b**2
assert s.expand(B*(F(b)-F(a))-A*(F(c)-F(b)))==0
Q=(1+t**2+t**4)/(1+t+t**2)**2
assert s.cancel(Q-(t**2-t+1)/(t**2+t+1))==0
assert s.cancel(Q-s.Rational(2,3)-(t**2-5*t+1)/(3*(t**2+t+1)))==0
assert s.simplify(s.diff(s.log(s.sqrt(F(n+1)/F(n))),n)-u*(1-u*n*(n+1))/(F(n)*F(n+1)))==0
# R16 helix, pitch per radian = R sqrt(x)
R=s.Symbol('R',positive=True)
length=2*s.pi*R*s.sqrt(1+x)
curvature=1/(R*(1+x))
torsion=s.sqrt(x)*curvature
assert s.simplify(length**2*(curvature**2+torsion**2)-4*s.pi**2)==0
assert s.simplify((length*torsion/(2*s.pi))**2-x/(1+x))==0
e,z=s.symbols("e z", real=True)
assert s.expand(e*z-e**2*z**2-(s.Rational(1,4)-(e*z-s.Rational(1,2))**2))==0
y=x/t**3
assert s.simplify(-t**5*s.diff(t**(-4)/(1+y),t)-(4+y)/(1+y)**2)==0
print('Symbolic checks passed')
def k(r):
    return 2*math.pi/math.log(r)
rows=[('R16 normalized', math.sqrt(1.5)),('R16 fractional',math.sqrt(2)),
      ('R14 Eq6 normalized', math.sqrt(2.75)),('R14 Eq6 fractional',math.sqrt(5)),
      ('Koide geometric',((5+math.sqrt(21))/2)**2),
      ('adjacent supremum',math.sqrt(2.5)),('adjacent triple maximum',math.sqrt(5/3)),
      ('adjacent triple next',math.sqrt(7/5))]
for label,r in rows:
    print(label,format(r,'.12g'),format(k(r),'.12g'))
def q012(eta):
    roots=[(1+(j*eta)**2)**(-.25) for j in range(3)]
    return sum(r*r for r in roots)/sum(roots)**2
lo,hi=0,100
for _ in range(70):
    mid=(lo+hi)/2
    if q012(mid)<2/3: lo=mid
    else: hi=mid
print('Q012 at eta=1',q012(1),'formal eta at 2/3',hi)
print('Retrospective comparisons')
for label,f in [('Fe II',31.3265306122449),('GWTC',9.7)]:
    r=math.exp(2*math.pi/f)
    print(label,'step',r,'implied x if zero reference',r**2-1,
          'minimum eta for one adjacent step',2*math.sinh(math.log(r)))
print('Fe difference in grid increments',(31.3265306122449-k(rows[0][1]))/(79.5/2499))
