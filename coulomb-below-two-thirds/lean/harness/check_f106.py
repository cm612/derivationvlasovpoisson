# Independent ledger for F106 (sg:error, cutoff r), F109 (sg:impulseweight rows) and F110 (restoration), outer level.
# Exponents of N, exact rationals. Each term derived from the text (see ISOLATED.md), not copied from the frozen script.
from fractions import Fraction as F
import sys
ok=True
def e(j): return F(j,10**6)
def lt(tag,lhs,rhs):
    global ok
    g=rhs-lhs
    if g<=0: ok=False
    print(f"  {'ok  ' if g>0 else 'FAIL'} {tag:60s} gap={float(g):.7f}")
p=e(100315); tau=e(-100194); W=e(-80276); R=e(-501919); h=e(-219583); d=e(-370559); d1=e(-390269)
D=F(-1,3); q=F(-1); lam=e(108759); Gam=e(108819); zeta=e(20)/1000   # zeta = eta/50 = 2e-8 -> exponent 0.00000002
zeta=F(2,10**8)
y0=F(-9,100); gam0=F(-1,100)
for beta in (F(739,1000),F(7,10)):
  eps=-beta
  print(f"beta={beta}")
  dp=-(1+h)/2; A0=(q+h)/2; r=dp-lam; T0=Gam+A0; Delta0=tau+T0
  bulk=1+3*tau              # W0 = N tau^3
  P=1+4*tau+A0              # P = N tau^4 A0
  B=q-2*R                   # B=q/R^2
  f=1+tau+2*R               # f = N tau R^2
  g=q+tau-2*R               # g = q tau/R^2
  mu=F(1,3)+h+F(2,3)*W      # mu_+ (wide)
  M=q-2*eps; s2=q-eps       # M=q/eps^2, s_*^2=q/eps
  target=A0-lam
  for muname,m in (("narrow",F(0)),("wide",mu)):
    pp=p+m
    print(" mu_+ =",muname)
    # --- F106(a): weighted tail
    lt("cut: R << r", R, r)
    lt("near cap: p sqrt(h/p) << N h r", (p+h)/2, 1+h+r)
    lt("hats mean: h R << A0/lam", h+R, target)
    lt("hats bias: h q << A0/lam", h+q, target)
    lt("repeat1: tau^2 << W0 A0/lam", 2*tau, bulk+target)
    lt("repeat2: q/h << A0/lam", q-h, target)
    lt("mean excess: qh/T0 << A0/lam", q+h-T0, target)
    lt("far split: sqrt(p q h^2/y0) << T0", (p+q+2*h-y0)/2, T0)
    lt("far split: p q h/y0^2 << T0", p+q+h-2*y0, T0)
    lt("positive row beyond y0: R T0/y0 << A0/lam", R+T0-y0, target)
    lt("positive row mean R h << A0/lam", R+h, target)
    lt("envelope bulk: p_+ q h W0 << W0 A0/lam", pp+q+h+bulk, bulk+target)
    lt("envelope atom: p_+ q h B/r^2 << W0 A0/lam", pp+q+h+B-2*r, bulk+target)
    lt("variance bulk: p_+ q h^2 W0^2 y0^2 << (W0A0/lam)^2", pp+q+2*h+2*bulk+2*y0, 2*(bulk+target))
    lt("variance atom: p_+ q h^2 W0 B/r << (W0A0/lam)^2", pp+q+2*h+bulk+B-r, 2*(bulk+target))
    lt("incidence: p B q h/r^2 << W0 A0/lam", p+B+q+h-2*r, bulk+target)
    lt("degree: p B << W0", p+B, bulk)
    lt("repeat prices: W0 q/h << W0 A0/lam", bulk+q-h, bulk+target)
    # --- F106(b): step error with cutoff r
    lt("critical: P/lam << p h  [N tau^4 h r]", 1+4*tau+h+r, p+h)
    lt("light dense: tau h^(5/2) tau^(5/2)/eps << p h", tau+F(5,2)*h+F(5,2)*tau-eps, p+h)
    Z0=q+h-r-gam0
    lt("exclusion tube: N^2 h Z0^2 (Z0/r)^2 << p", 2+h+2*Z0+2*(Z0-r), p)
    lt("Z0/r << 1", Z0-r, 0)
    lt("heavy v>r: tau^4 gam0 r/h^2 << p h", 4*tau+gam0+r-2*h, p+h)
    lt("heavy v>r constant: tau^3 gam0 << p h", 3*tau+gam0, p+h)
    lt("matrix count: p q/r^3 << N", p+q-3*r, 1)
    # --- F109: conditions per row (m, W)
    rows=((1,bulk),(2,bulk+g),(1,bulk+f),(1,1+5*tau+f))
    for m_,W_ in rows:
        lt(f"F109 row m={m_}: p_+ Gam^m B << W", pp+m_*Gam+B, W_)
        lt(f"F109 row m={m_}: p_+ Gam^(m-1) A0 y0 << 1", pp+(m_-1)*Gam+A0+y0, 0)
        lt(f"F109 row m={m_}: p_+ Gam^(2m-2) h y0^2 << 1", pp+(2*m_-2)*Gam+h+2*y0, 0)
    lt("F109: Gam h << tau", Gam+h, tau)
    lt("F109: Gam q << tau g A0", Gam+q, tau+g+A0)
    lt("F109 repeat: T0^(m-1) q/(tau g) << A0^m (m=1)", q-tau-g, A0)
    lt("F109 repeat: T0 q/(tau g) << A0^2 (m=2)", T0+q-tau-g, 2*A0)
    lt("F109 repeat: T0 h/tau << A0 (m=1)", T0+h-tau, A0)
    lt("F109 repeat: p B T0^m << W A0^m (m=1,row1)", p+B+T0, bulk+A0)
    # --- F110: restoration
    Sx=max(2*zeta+f, R-eps+2*tau+f)+P    # S = P(N^{2zeta} f + (R/eps) tau^2 f)
    s_star2=s2
    lt("F110: s*^2 S << p h^2", s_star2+Sx, p+2*h)
    lt("F110: v << h  (v ~ s*^2)", s_star2, h)
    lt("F110: N^{2zeta} << R/eps", 2*zeta, R-eps)
    lt("F110: M Delta0 P g/Gam << p h^2 (variance of frozen sum)", M+Delta0+P+g-Gam, p+2*h)
    lt("F110 bisection window: 1+S/(ph) << h/v", max(0,Sx-p-h), h-s_star2)
print("ALL OK" if ok else "SOME FAILED")
sys.exit(0 if ok else 1)
