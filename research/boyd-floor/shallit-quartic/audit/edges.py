"""Reconstruct the crossing by formal Newton iteration and direct floor-plus-one."""
from flint import ctx, fmpq, fmpq_series as S, fmpz

ctx.cap = 14
t = S([0,1])
def small_root(start):
    z = S([start])
    for _ in range(5):
        z -= (t*(z**4-z-1)-z**3+z)/(t*(4*z**3-1)-3*z**2+1)
    return z

p = small_root(1)
r = -small_root(-1)
y = S([])
for _ in range(5):
    y -= (t*(1-y**3-y**4)-y+y**3)/(t*(-3*y**2-4*y**3)-1+3*y**2)

def amp(z):
    # y^2/t times the amplitude, using P' without factorization.
    return z**2*(z**2-1)*(1-y*z)**2/(4*t*z**3-3*z**2+1-t)

logamp = (amp(p)/amp(-r)).log()
logroots = (r/p).log()
before = logamp - 2*logroots/t + 3*logroots
after = logamp - 2*logroots/t + logroots
print("log-amplitude margins through cubic, at n=2a-3 and n=2a-1:",
      list(before)[:4], list(after)[:4])
assert before[2]>2 and after[3]==fmpq(-32,3) and list(after)[:3]==[0,0,0]

def check(a):
    # b=(1-x^2)/D, expressed in coefficient form. c_j=b_(j+1).
    b = [fmpz(1)]
    u, v = fmpz(a), fmpz(a*a-1)
    tie = None
    for j in range(1,2*a+3):
        value = a*b[-1] - (j==2)
        if j>=3: value -= (a-1)*b[-3]
        if j>=4: value += b[-4]
        b.append(value)
        if j<=2: continue
        quotient, rem = divmod(v*v,u)
        w = quotient+1
        if not rem: tie = j-1
        if j<=2*a+1: assert value==w, (a,j)
        else: assert value+1==w, (a,j)
        u,v=v,w
    return tie

ties = [(a,k) for a in list(range(2,401))+[511,512,513,1024,1536] if (k:=check(a)) is not None]
print("404 parameters from 2 through 1536 verified; last exact ratio per parameter", ties)
