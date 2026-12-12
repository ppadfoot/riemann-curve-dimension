"""Exact finite and symbolic checks for the Riemann curve proof. Python 3 and SymPy."""
import sympy as sp
from itertools import product
a, y, t = sp.symbols("a y t", positive=True)
xp = 1/(a+t)
yp = 1/(a+y)
def rho(x,y):
    return (1+y)/(1+x*y)**2
def check(expr):
    assert sp.simplify(expr)==0, expr
p = (1+y)/((a+y)*(a+y+1))
check(rho(xp,y)*xp**2 - p*rho(t,yp))
# Compare both joint measures in common coordinates (t,y).
check(xp**2/(1+xp*y)**2 - yp**2/(1+t*yp)**2)
check(p*(a+y)**2*(1+yp)/(1+y)-1)
check((a+t)*(1+y*xp)-(a+y)*(1+t*yp))
print('Symbolic density, Jacobian, entropy and weight identities passed.')
# (k,s) acts by exp(i k pi/4) times identity for s=1 and conjugation for s=-1.
def step(state,a):
    i,k,s = state
    j={2:4,3:3,4:2}[i]
    if a%2: j={2:2,3:4,4:3}[j]
    return (j,(k+s*(5-a*(i==4)))%8,-s)
states=set(product((2,3,4),range(8),(-1,1)))
for a in range(1,9):
    assert {step(z,a) for z in states}==states
for z in states:
    i,k,s=z
    if i==4:
        assert step(step(z,1),2)==(4,(k-s)%8,s)
left=states.copy()
while left:
    orb={min(left)}
    while True:
        new=orb|{step(z,a) for z in orb for a in range(1,9)}
        if orb==new: break
        orb=new
    assert {z[0] for z in orb}=={2,3,4}
    print('Transitive component:',len(orb),'states')
    left-=orb
print('All permutations and 45 degree rotations passed.')

# Section 9. Verify the inverse action modulo 2 directly.
labels={(1,1):3,(0,1):4,(1,0):2}
for a in (1,2):
    for (p,q),label in labels.items():
        assert labels[((q-a*p)%2,p)]==step((label,0,1),a)[0]
print('Parity labels verified for all nonzero columns and both parities.')

# Scale and exponent identities. No data are used as estimates of dimensions.
chi, eps, eta, N, w, v, u = sp.symbols('chi eps eta N w v u', positive=True)
check((chi-(1-sp.Rational(3,4))*(chi-3*chi/4))/(3*chi/4)-sp.Rational(5,4))
check(chi/(3*chi/4)-sp.Rational(4,3))
check(3*(chi+eps)/4-(3*chi/4+eps)+eps/4)
check((w**sp.Rational(3,4)*u**(-sp.Rational(3,4)))**sp.Rational(4,3)-w/u)
check(w**sp.Rational(1,4)*(w/u)**sp.Rational(3,4)-w*u**(-sp.Rational(3,4)))
print('Exponents verified.')

# Check (4.2) and (4.5) at integrand level for symbolic data in dimension 2.
r=sp.symbols('r',positive=True)
def vec(name):
    return sp.Matrix([sp.Function(name+str(i))(y) for i in [1,2]])
z=sp.Matrix(sp.symbols('z1 z2'))
f=vec('f')
g=f.diff(y)
b=vec('b')
m=vec('m')
p=sp.Function('p')(y)
beta=p.diff(y)/p
zeta=(z-f)/r
K=p*sp.exp(-zeta.dot(zeta)/2)
check(r*K.diff(y)/K - (zeta.dot(g)+r*beta))
for c in r*(K*zeta).diff(y)/K+g-zeta*(zeta.dot(g)+r*beta): check(c)
prod=(g-b).dot(m)*K
check(r*prod.diff(y)/K-((g-b).dot(m)*zeta.dot(g)+
       (g-b).dot(r*m.diff(y))+r*(g.diff(y)-b.diff(y)+beta*(g-b)).dot(m)))
print('Kernel and integration-by-parts identities verified.')
