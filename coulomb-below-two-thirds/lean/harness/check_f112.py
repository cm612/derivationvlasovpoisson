# F112 (inner current term) scale ledger, inner level, both beta
from fractions import Fraction as F
import sys
ok=True
def e(j): return F(j,10**6)
def lt(tag,lhs,rhs):
    global ok
    g=rhs-lhs
    if g<=0: ok=False
    print(f"  {'ok  ' if g>0 else 'FAIL'} {tag:62s} gap={float(g):.7f}")
p=e(100315); tau=e(-100194); R=e(-501919); rho=e(-565751); b=F(-9,100)
h=e(-260880); d=e(-370559); q=F(-1); dplus=-(1+h)/2
M=F(0)  # M = q/eps^2 uses beta below
for beta in (F(739,1000),F(7,10)):
    eps=-beta
    r=dplus-e(11500)
    Delta=2*h+q-2*r
    M=q-2*eps
    print(f"[inner beta={beta}] r={float(r):.6f} Delta_c={float(Delta):.6f}")
    lt("R << r", R, r); lt("r << d", r, d)
    lt("(p/N)^{1/3} << q/r^2", (p-1)/3, q-2*r)
    lt("Delta_c << rho", Delta, rho)
    lt("Delta_c/h << b", Delta-h, b)
    lt("N h^3 (R+r) << p h", 1+3*h+max(R,r), p+h)
    lt("p h^2 R M q/r^3 << p h", p+2*h+R+M+q-3*r, p+h)
    Bq=q-2*R   # B=q/R^2
    for muname,m in (("narrow",F(0)),("wide",F(1,3)+h+F(2,3)*F(-80276,10**6))):
        pp=p+m
        lt(f"conc1 p_+ q h (N h + p B/r^2) << N h q/r [{muname}]", pp+q+h+max(1+h,p+Bq-2*r), 1+h+q-r)
        lt(f"conc2 p_+ q h^2 N h (N h + p B/r) << (N h q/r)^2 [{muname}]", pp+q+2*h+1+h+max(1+h,p+Bq-r), 2*(1+h+q-r))
        lt(f"variance M Delta_c N h^2 q/r << p h^2 [{muname}]", M+Delta+1+2*h+q-r, p+2*h)
    lt("position integral h * N h^2 q/r << p h", h+1+2*h+q-r, p+h)
    lt("N h^3 r << p h", 1+3*h+r, p+h)
    lt("h q/r^3 row: (hq/r^3)*h^2 R ... = h^3 R q/r^3 << h", 3*h+R+q-3*r, h)
print("ALL OK" if ok else "SOME FAILED")
sys.exit(0 if ok else 1)
