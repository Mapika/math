"""Exact polynomial sign checks for the two-parameter truncate sequences."""
from flint import fmpz_mpoly_ctx, fmpz_poly

ctx = fmpz_mpoly_ctx.get(("h","b"))
h,b = ctx.gens()
one = h**0
y = h*b
X1 = fmpz_poly([1,1])

def transform(values, scale):
    # Coefficients after x=z/(scale*(1+z)), clearing denominators.
    n=len(values)-1
    rev=fmpz_poly([v * scale**j for j,v in enumerate(reversed(values))])(X1)
    return [rev[n-i] for i in range(n+1)]

def sign_rectangle(f, lower):
    terms=f.to_dict()
    assert terms
    m=max(i for i,j in terms); n=max(j for i,j in terms)
    rows=[transform([terms.get((i,j),0) for i in range(m+1)],lower) for j in range(n+1)]
    column=[transform([row[i] for row in rows],1) for i in range(m+1)]
    assert all(min(v)>=0 for v in column)
    assert any(v[-1]>0 for v in column)  # includes the edge b=1.

def investigate(l,m,lower):
    r=[one,h*(1-sum(y**(e-1) for e in range(3,l+1)))]
    for i in range(2,l+1):
        r.append(-h*sum(y**(e-i) for e in range(max(3,i),l+1)))
    order=l+m; w=[one]
    for n in range(1,order+9):
        w.append(-sum(r[i]*w[n-i] for i in range(1,min(l,n)+1)))
    for n in range(1,order+2):
        sign_rectangle(1+2*w[n],lower); sign_rectangle(1-2*w[n],lower)
    for n in range(m+2-l,m+2):
        sign_rectangle(w[n],lower)
    sign_rectangle(sum(w[:m+1]),lower)
    for n in range(6,order+6):
        d=(w[n+2]-y*w[n+3])//h
        assert h*d == w[n+2]-y*w[n+3]
        sign_rectangle(d,lower)
        sign_rectangle(15-16*d,lower)
    print('all feedback and error signs passed',l,m,flush=True)

for l,m,lower in ((6,12,4),(7,8,5)):
    investigate(l,m,lower)

# Reuse the two formal indeterminates now as a and k.
a,k = h,b
c=[]
for n in range(8):
    f = a if n==0 else int(n==1)-int(3<=n<=6)
    c.append(f+k*sum((a if j==0 else 1 if j==1 else -1)*c[n-j-1]
                     for j in (0,1,3,4,5,6) if j<n))

def positive_orthant(f):
    terms=f.to_dict()
    assert min(terms.values()) >= 0 and terms.get((0,0),0)>0

for n in range(5):
    rem=c[n+1]**2-c[n]*c[n+2]
    positive_orthant(rem.compose(a+4,k+1))
    positive_orthant((c[n]-rem).compose(a+4,k+1))
R=c[6]**2-c[5]*c[7]
for sign in [1,-1]:
    positive_orthant((c[5]+sign*R).compose(a+4,k+1))

# Exactly one change of sign in coefficients of R considered as a polynomial in k.
for i in range(6):
    coeff=ctx.from_dict({(p,0):v for (p,j),v in R.to_dict().items() if j==i})
    positive_orthant((coeff if i<5 else -coeff).compose(a+4,k))

exception={4,6,7,10,14,18,22,26,30,34}
def cut(a0):
    return (12*a0-9)//16+int(a0 in exception)

for a0 in range(4,36):
    K=cut(a0)
    assert R(a0,K)>=0 and R(a0,K+1)<0
for a0 in range(36,40):
    K=cut(a0)
    positive_orthant(R.compose(a0+4*a,K+3*a))
    positive_orthant(-R.compose(a0+4*a,K+3*a+1))
print('All initial floor and sharp integer cutoff inequalities verified.')
