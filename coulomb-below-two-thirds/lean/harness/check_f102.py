# Independent recomputation of the term ledger of F102 (proof of new:prop, L7554-8036), both levels, both beta,
# narrow (mu_+=1) and wide (mu_+=N^{1/3} h W^{2/3}) multiplicities.  Exponents in units of 10^-6; strict gaps.
from fractions import Fraction as F
import sys
ok=True
def e(j): return F(j,10**6)
p=e(100315); tau=e(-100194); W=e(-80276); ds=e(-130440); rho=e(-565751); R=e(-501919)
h_in=e(-260880); d_in=e(-370559); h1=e(-219583); d1=e(-390269); D=F(-1,3); q=F(-1)
L0=e(20000)
def lt(tag,lhs,rhs):
    global ok
    g=rhs-lhs
    if g<=0: ok=False
    print(f"  {'ok  ' if g>0 else 'FAIL'} {tag:52s} gap={float(g):.6f}")
for level in ("inner","outer"):
  h = h_in if level=="inner" else h1
  d = d_in if level=="inner" else d1
  Lt = (2*h1-tau) if level=="inner" else h1        # L_time = h1^2/tau (inner) or h1 (outer)
  dp = -(1+h)/2                                    # d_+ = (N h)^(-1/2)
  Bs = q-3*d                                       # B_* = q/d^3
  r0 = D+p/3
  for beta in (F(739,1000),F(7,10)):
    eps=-beta; M=q-2*eps; s2=q-eps
    print(f"[{level}, beta={beta}]  h={float(h):.6f} d={float(d):.6f}")
    lt("mean price N tau^3 h1 sqrt(q h1) < p h1 (outer) / N tau^2 h1^2 sqrt(q h_in) < p h_in (inner)",
       (1+3*tau+h1+(q+h1)/2) if level=="outer" else (1+2*tau+2*h1+(q+h_in)/2), p+(h1 if level=="outer" else h_in))
    lt("A1/A2 exterior+near: N tau^3 L_time sqrt(qh) < p h", 1+3*tau+Lt+(q+h)/2, p+h)
    lt("A1 near: N tau^3 L_time h d_+ < p h", 1+3*tau+Lt+h+dp, p+h)
    lt("A3 coincidence: tau^3 < p h", 3*tau, p+h)
    lt("A4 N tau^2 q h^2/R < p h", 1+2*tau+q+2*h-R, p+h)
    lt("B1 light dense: tau h^(5/2) tau^(5/2)/eps < p h", tau+F(5,2)*h+F(5,2)*tau-eps, p+h)
    mat = (q-2*d) if level=="outer" else (h+Bs+ds)
    for name,a1 in (("h",h),("q/d^2",q-2*d),("r0",r0),("matrix",mat),("h^2B*",2*h+Bs)):
        lt(f"B2 sparse fixed N tau^4 h^3 a1 [a1={name}] < p h", 1+4*tau+3*h+a1, p+h)
        lt(f"C1 h^3 B* a1 [a1={name}] < sqrt(qh)", 3*h+Bs+a1, (q+h)/2)
    lt("C1'' heavy transfer: N tau^4 sqrt(qh) h^2 B* < p h", 1+4*tau+(q+h)/2+2*h+Bs, p+h)
    # Deterministic part of a heavy matrix term (L7611-7615): transfer tau/h_1 into Theta, i.e. the cost is the L_time version:
    for name,a1 in (("h",h),("q/d^2",q-2*d)):
        lt(f"C1 deterministic heavy, transferred prefactor: N tau^3 L_time h^3 B* a1 [a1={name}] < p h", 1+3*tau+Lt+3*h+Bs+a1, p+h)
    # Literal reading "outside factor tau" WITHOUT the transfer would fail (outer): N tau^4 h^3 B* a1 < p h has gap -0.011, and N tau^4 h d_+ < p h gap -0.109.
    # These forms are not claimed (L7598-7611 says which terms use L_time, which tau, and that the deterministic heavy part uses the transfer).
    lt("B3 edge at j only: N tau^2 h^3 d_+ < p h", 1+2*tau+3*h+dp, p+h)
    lt("B4a tau h^2 N tau^3 h d_+ < p h", tau+2*h+1+3*tau+h+dp, p+h)
    lt("B4b tau h^2 p M sqrt(h/p) < p h", tau+2*h+p+M+(h-p)/2, p+h)
    lt("C2 h^2 B* < tau^2", 2*h+Bs, 2*tau)
    lt("C3 (A2 cost)*h^2 B* < p h", 1+3*tau+Lt+h+dp+Bs+2*h, p+h)
    lt("D0 L0(tau^2+f_rho) < 1  [f_rho=N tau rho^2]", L0+max(2*tau, 1+tau+2*rho), 0)
    for mu_name,mu in (("narrow",F(0)),("wide",F(1,3)+h+F(2,3)*W)):
        lt(f"D1 mu N h^3 f_rho L0 q/rho < h [{mu_name}]", mu+1+3*h+(1+tau+2*rho)+L0+q-rho, h)
        lt(f"D2 (1+M/L0) tau^3 mu (q/d^2+h) < 1 [{mu_name}]", max(0,M-L0)+3*tau+mu+max(q-2*d,h), 0)
        lt(f"D3 (M tau^2/L0+tau^3) tau h mu p (q/d^2+h) < p h [{mu_name}]", max(M+2*tau-L0,3*tau)+tau+h+mu+max(q-2*d,h), p+h)
print("ALL OK" if ok else "SOME FAILED")
sys.exit(0 if ok else 1)
