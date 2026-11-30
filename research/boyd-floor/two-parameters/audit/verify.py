"""Independent exact reconstruction; run with python-flint."""
from math import comb
from flint import fmpz_mpoly_ctx

ctx = fmpz_mpoly_ctx.get(("s", "t"))
s, t = ctx.gens()


def sign_test(P, A):
    # Prove the sign on (0,1/A) x (0,1] with integer interval bounds.
    coefficients = P.to_dict()
    low_h = min(i for i, j in coefficients)
    low_b = min(j for i, j in coefficients)
    terms = [(i-low_h, j-low_b, int(c)) for (i,j),c in coefficients.items()]
    M, N = max(i for i,j,c in terms), max(j for i,j,c in terms)

    def visit(i0, j0, d):
        D = 2**d
        # Each monomial is monotone, so sign(c) selects the correct corner.
        def powers(u, v, n):
            return [u**i * v**(n-i) for i in range(n+1)]
        h0 = powers(i0,A*D,M)
        h1 = powers(i0+1,A*D,M)
        b0 = powers(j0,D,N)
        b1 = powers(j0+1,D,N)
        lower = sum(c * (h0[i]*b0[j] if c>0 else h1[i]*b1[j]) for i,j,c in terms)
        if lower > 0:
            return d, 1
        if d >= 7:
            # At the origin some reduced polynomials have a zero with positive
            # inward derivatives. A local positive Bernstein coefficient suffices.
            return local_bernstein(i0,j0,D), 1
        sub = [visit(2*i0+u,2*j0+v,d+1) for u in (0,1) for v in (0,1)]
        return max(r for r,n in sub), sum(n for r,n in sub)

    def local_bernstein(i0,j0,D):
        # For z=(i0+(i0+1)Z)/(AD(1+Z)), evaluate the cleared numerator.
        def table(u,v,degree):
            out = []
            for n in range(degree+1):
                row = []
                for j in range(degree+1):
                    val = sum(comb(n,l)*u**(n-l)*(u+1)**l*comb(degree-n,j-l)
                              for l in range(max(0,j-degree+n), min(n,j)+1))
                    row.append(val*v**(degree-n))
                out.append(row)
            return out
        H,B = table(i0,A*D,M),table(j0,D,N)
        work = [[0]*(M+1) for _ in range(N+1)]
        for i,j,c in terms:
            for p in range(M+1):
                work[j][p] += c*H[i][p]
        grid = [[sum(work[j][p]*B[j][q] for j in range(N+1)) for q in range(N+1)] for p in range(M+1)]
        assert all(min(row)>=0 for row in grid)
        # Require strictness in both directions at closed nonzero subdivision edges,
        # including corners. The global h=0 and b=0 edges are excluded.
        for PP in ([0], [M],range(M+1)):
            for QQ in ([0], [N],range(N+1)):
                if PP==[0] and i0==0 or QQ==[0] and j0==0:
                    continue
                assert any(grid[p][q] for p in PP for q in QQ)
        return 7

    return visit(0,0,0)


def audit_windows(l,m,A):
    y = s*t
    # Backward synthetic division from the leading coefficient of D.
    R = [s**0]+[0]*l
    last = 0
    for j in range(l,0,-1):
        next_term = (1 if j==1 else 0)-(1 if j>=3 else 0)
        R[j] = y*last + s*next_term
        last = R[j]
    # Geometric series via Newton inversion to avoid the submitted convolution.
    count = m+l+9
    W = [s**0]
    while len(W)<count:
        length = min(2*len(W),count)
        residues = [sum(R[i]*W[j-i] for i in range(max(0,j-len(W)+1),min(l,j)+1))
                    for j in range(length)]
        W = [(2*W[j] if j<len(W) else 0)-sum(W[i]*residues[j-i] for i in range(min(j,len(W)-1)+1))
             for j in range(length)]
    checks = [1+eps*2*W[j] for eps in (1,-1) for j in range(1,l+m+2)]
    checks += W[m+2-l:m+2] + [sum(W[:m+1])]
    for n in range(6,l+m+6):
        E = W[n+2]-y*W[n+3]
        checks.extend([E, 15*s-16*E])
    counts = [sign_test(f,A) for f in checks]
    print('degree',l+1,'tests',len(checks),'maximum depth',max(d for d,c in counts),
          'terminal boxes',sum(c for d,c in counts),flush=True)


def coefficients(a,k,l,count):
    # F/(1-kxF) = sum (kx)^j F^(j+1).
    f = [a,1,0]+[-1]*(l-2)
    power = [1]
    result = [0]*count
    for j in range(count):
        power = [sum(power[n-i]*f[i] for i in range(max(0,n+1-len(power)),min(n,len(f)-1)+1))
                 for n in range(count-j)]
        for n,v in enumerate(power):
            result[j+n] += k**j*v
    return result


def newton_positive(rows):
    # All Newton finite differences at zero nonnegative certify integer positivity.
    remaining = list(rows)
    assert remaining[0]>0
    while remaining:
        assert remaining[0]>=0
        remaining = [v-u for u,v in zip(remaining,remaining[1:])]


def boundary():
    c = coefficients(s,t,6,8)
    d = [c[n+1]**2-c[n]*c[n+2] for n in range(6)]
    J = d[-1]
    print('J as polynomial in k, constant first', [str(sum(v*s**i for (i,z),v in J.to_dict().items() if z==j)) for j in range(6)])
    assert J.degrees()[1]==5
    def grid(f):
        M,N = f.degrees()
        values = [[f(4+i,1+j) for i in range(M+1)] for j in range(N+1)]
        assert values[0][0]>0
        while values:
            col = values[0]
            while col:
                assert col[0]>=0
                col = [y-x for x,y in zip(col,col[1:])]
            values = [[y-x for x,y in zip(row,row2)] for row,row2 in zip(values, values[1:])]
    for n in range(5):
        grid(d[n]); grid(c[n]-d[n])
    grid(c[5]+J); grid(c[5]-J)
    for j in range(6):
        C = sum(v*s**i for (i,z),v in J.to_dict().items() if z==j)
        newton_positive([(-1 if j==5 else 1)*C(4+i,0) for i in range(C.degrees()[0]+1)])
    corrections = []
    def flat(a):
        return (12*a-9)//16
    for a in range(4,36):
        K=next(k-1 for k in range(1,a+2) if J(a,k)<0)
        if K!=flat(a):
            assert K==flat(a)+1
            corrections.append(a)
    for r in range(36,40):
        for offset,sgn in [(0,1),(1,-1)]:
            # Compose with an affine parameter; total degree bounds its degree.
            newton_positive([sgn*J(r+4*i,flat(r)+3*i+offset) for i in range(sum(J.degrees())+1)])
    assert corrections==[4,6,7,10,14,18,22,26,30,34]
    print('exceptional cutoff correction', corrections, flush=True)
    tested = 0
    for a in [*range(4,61),101,1000,10**20+17]:
        K=flat(a)+int(a in corrections)
        for k in set([1,2,3,*range(max(1,K-2),K+4),2*K+1,10**9+7]):
            if a==4 and k>3:
                continue
            l=6 if k<=K else 7
            # Direct, independent floor computations through term 150.
            values = [a,k*a**2+1]
            for j in range(149):
                values.append(values[-1]**2//values[-2])
            f = [a,1,0]+[-1]*(l-2)
            assert all(x==(f[n] if n<len(f) else 0)
                       +k*sum(f[i]*values[n-i-1] for i in range(min(n,len(f))))
                       for n,x in enumerate(values))
            tested += 1
    print('two-parameter floor instances through term 150',tested,flush=True)

if __name__=='__main__':
    boundary()
    audit_windows(6,12,4)
    audit_windows(7,8,5)
