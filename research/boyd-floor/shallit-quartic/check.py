"""Exact rational polynomial and finite-integer checks. Requires python-flint."""
from flint import fmpq_poly as P, fmpq

T=P([0,1]); cutoff=256
class Rat:
    def __init__(self,n,d=1):
        if isinstance(n,Rat):self.n,self.d=n.n,n.d;return
        n,d=P(n),P(d)
        g=n.gcd(d);self.n,self.d=n//g,d//g
        if self.d.leading_coefficient()<0:self.n,self.d=-self.n,-self.d
    def __add__(self,b):
        b=Rat(b);return Rat(self.n*b.d+b.n*self.d,self.d*b.d)
    __radd__=__add__
    def __neg__(self):return Rat(-self.n,self.d)
    def __sub__(self,b):return self+-Rat(b)
    def __rsub__(self,b):return Rat(b)+-self
    def __mul__(self,b):b=Rat(b);return Rat(self.n*b.n,self.d*b.d)
    __rmul__=__mul__
    def __truediv__(self,b):b=Rat(b);return Rat(self.n*b.d,self.d*b.n)
    def __rtruediv__(self,b):return Rat(b)/self
    def __pow__(self,k):return Rat(self.n**k,self.d**k)

def sign(p):
    coeff=list(p)
    while coeff and coeff[0]==0:coeff.pop(0)
    assert coeff
    e=sum(abs(v)*fmpq(1,cutoff)**j for j,v in enumerate(coeff[1:],1))
    assert abs(coeff[0])>e,(coeff[0], e)
    return 1 if coeff[0]>0 else -1

def positive(f):
    v=Rat(f)
    assert sign(v.n)*sign(v.d)==1

def brackets(x,eq,slope):
    for j in range(1,6):
        x-=T**j*eq(x)[j]/slope
    for radius in (2,8,64,256):
        lo,hi=x-radius*T**6,x+radius*T**6
        if sign(eq(lo))*sign(eq(hi))<0:
            return Rat(lo),Rat(hi)
    raise AssertionError('root bracket')

def eq(x): return T*(x**4-x-1)-x**3+x
def eqy(x): return T*(1-x**3-x**4)-x+x**3
p,P1=brackets(P([1]),eq,-2)
minusR,minusr=brackets(P([-1]),eq,-2);r,R=-minusr,-minusR
h,H=brackets(P(),eq,1);y,Y=brackets(P(),eqy,-1)
t=Rat(T)
for f in [p-(1-t),r-(1-t),R-p,1-R, 1-P1, r-P1, h,2*t-H, p-H,y,2*t-Y]:
    positive(f)
# B=(1+t(r+1/r))/(1-t(p+1/p)) (1-yp)/(1+yr) (r+h)/(p-h)
# The crude bound x_lo uses r and P1, x_hi uses R and p.
xlo=r/P1-1;xhi=R/p-1
bLo=(1+t*(r+1/R))/(1-t*(p+1/P1))*(1-Y*P1)/(1+Y*R)*(r+h)/(P1-h)
bHi=(1+t*(R+1/r))/(1-t*(P1+1/p))*(1-y*p)/(1+y*r)*(R+H)/(p-H)
for f in (1-t*(P1+1/p),1-Y*P1,xlo,1-xhi,bLo-1,2-bHi): positive(f)
zlo=bLo-1; zhi=bHi-1
positive(zlo-zlo**2/2+zlo**3/3-zlo**4/4 - (2/t-1)*xhi - 2*t**2)
positive((2/t+1)*(xlo-xlo**2/2) - (zhi-zhi**2/2+zhi**3/3))
# Bounds for residues W_i=A_i(q-lambda_i)^2, with minus sign removed at h.
wP=P1**2/(1-t*(P1+1/p))*(1-y*p)/(y/t)/(p-H)/(p+r)
wR=R**2/(1+t*(r+1/R))*(1+Y*R)/(y/t)/(r+h)/(r+p)
wr=r**2/(1+t*(R+1/r))*(1+y*r)/(Y/t)/(R+H)/(R+P1)
wH=H**2/y/(p-H)/(h+r)
for f in [wr-fmpq(1,3), fmpq(2,3)-wR,2*t-wH,
          1-wP*P1**2-wR*R**2, 2*t-(wP+wR+wH)/(1/Y-1)]:
    positive(f)
print('All rational polynomial sign certificates passed.')

def candidate(a,n):
    c=[]
    for j in range(n+1):
        c.append({0:a,1:-1,2:1-a,3:1}.get(j,0)+sum(b*c[j-l] for l,b in ((1,a),(3,1-a),(4,1)) if l<=j))
    return c

for a in range(2,cutoff):
    c=candidate(a,2*a+1)
    for n in range(2*a):
        v=c[n]*c[n+2]-c[n+1]**2
        if n<2*a-1:assert 0<v<=c[n]
        else:assert -c[n]<v<=0
print('All small parameters passed.')
