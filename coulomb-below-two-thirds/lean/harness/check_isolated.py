# Exact-rational checks of the inequalities used in ISOLATED.md (items F67, F75, F92, F95, F106, F109, F110, F126).
# Exponents in units of 10^-6 (N^{j*1e-6}); inequality "lhs<rhs" means N^lhs << N^rhs (strict, margin printed).
from fractions import Fraction as F
import sys
ok = True
def lt(name, lhs, rhs):
    global ok
    gap = rhs - lhs
    flag = "ok " if gap > 0 else "FAIL"
    if gap <= 0: ok = False
    print(f"{flag} {name}: gap = {gap} (= {float(gap):.6f})")
e = lambda j: F(j, 10**6)
p=e(100315); tau=e(-100194); h=e(-260880); d=e(-370559); H=e(-173979); W=e(-80276)
h1=e(-219583); d1=e(-390269); sig=e(-658567); u0=e(-90253); Dp=e(-350052); D=F(-1,3); q=F(-1)
Ustar=e(-43635); hm=h1+e(-14200); hin=h
lam=e(108759); Gam=e(108819)
for beta in (F(739,1000), F(7,10)):
    eps=-beta
    print("beta =", beta)
    # F92 (outer small-pair bootstrap)
    lt("F92 D' < h1 u0", Dp, h1+u0)
    lt("F92 h1 q/(d1 u0) < eps", h1+q-d1-u0, eps)
    r0 = D + p/3
    lt("F92 h1^2 r0 < eps", 2*h1+r0, eps)
    lt("F92 h1^2 q/D'^2 < eps", 2*h1+q-2*Dp, eps)
    mu_plus_exp = h1 - (D - F(2,3)*W)
    pp = p + mu_plus_exp
    lt("F92 p_+ q < eps", pp+q, eps)
    lt("F92 pD < h1", p+D, h1)
    lt("F92 sqrt(p) D < h1", p/2+D, h1)
    lt("F92 sqrt(p q h) < h D (Bernstein, F92 far)", (p+q+h1)/2, h1+D)
    lt("F92 N h D'^2 u0^4 < 1", 1+h1+2*Dp+4*u0, 0)
    lt("F92 N^2 h^4 sigma^2 < 1", 2+4*h1+2*sig, 0)
    lt("F92 N^2 h eps^2 u0^4 < p", 2+h1+2*eps+4*u0, p)
    lt("F92 N^3 h^2 eps^2 d^2 u0^4 < p", 3+2*h1+2*eps+2*d1+4*u0, p)
    # F91 inheritance (outer)
    lt("F91 h_m^3 < p d1^2", 3*hm, p+2*d1)
    lt("F91 h1^3 hin < p d1^2 h_m", 3*h1+hin, p+2*d1+hm)
    lt("F91 hin H < d1", hin+H, d1)
    # F106 critical: P/lambda << p h, P = N tau^4 A0, A0 = sqrt(q h)
    A0=(q+h1)/2
    P=1+4*tau+A0
    lt("F106 P/lambda < p h1", P-lam, p+h1)
    lt("F106 Gamma > lambda (qh/T0 < A0/lambda)", lam, Gam)
    T0=Gam+A0
    lt("F106 q h/T0 < A0/lambda", q+h1-T0, A0-lam)
    # F109 scale conditions
    mu_p = pp
    y0=F(-9,100)
    for m in (1,2):
        lt(f"F109 p_+ Gam^{m-1} A0 y0 < 1 (m={m})", mu_p+(m-1)*Gam+A0+y0, 0)
        lt(f"F109 p_+ Gam^{2*m-2} h y0^2 < 1 (m={m})", mu_p+(2*m-2)*Gam+h1+2*y0, 0)
    lt("F109 Gam h < tau", Gam+h1, tau)
    # F126: m = 2ap, sqrt(a p)/sqrt(R) etc. with R = tau
    R=tau
    lt("F126 pR >> 1", 0, p+R)
    lt("F126 p q/R^2 << 1", p+q-2*R, 0)
print("ALL OK" if ok else "SOME FAILED")
sys.exit(0 if ok else 1)
