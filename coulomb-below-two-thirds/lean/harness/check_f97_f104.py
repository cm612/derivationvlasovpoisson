# F97 (new:movingpowers) and F104 (marker excess, a_mark) scale ledger, inner and outer, both beta, narrow/wide mu_+.
from fractions import Fraction as F
import sys
ok=True
def e(j): return F(j,10**6)
def lt(tag,lhs,rhs):
    global ok
    g=rhs-lhs
    if g<=0: ok=False
    print(f"  {'ok  ' if g>0 else 'FAIL'} {tag:64s} gap={float(g):.7f}")
p=e(100315); tau=e(-100194); W=e(-80276); R=e(-501919); rho=e(-565751); b=F(-9,100)  # fine-predictor speed cutoff b=N^{-90/1000} (L5347), NOT the group radius b of the scale table
h_in=e(-260880); d_in=e(-370559); h1=e(-219583); d1=e(-390269)
D=F(-1,3); q=F(-1); zeta=F(2,10**8)
Jt_out=e(15295); um_extra=e(27000); u0=e(-90253)
for level in ("inner","outer"):
  h=h_in if level=="inner" else h1; d=d_in if level=="inner" else d1
  Jt=0 if level=="inner" else Jt_out
  hp=h+Jt                      # h' = J_t h
  ell=h1 if level=="inner" else tau   # l: inner h_1, outer tau (L_time=l h1/tau)
  dp=-(1+h)/2
  for beta in (F(739,1000),F(7,10)):
    eps=-beta
    A=1+tau+rho; f=1+tau+2*R; fp=1+hp+2*R; g=q+tau-2*R
    fh=1+h+2*R; frho=1+tau+2*rho
    print(f"[{level} beta={beta}] h'={float(hp):.6f}")
    lt("97a  A f' (h')^2 << p h", A+fp+2*hp, p+h)
    lt("97b  A f' (g h'/tau)(R/d_+ + h'/tau) << p h", A+fp+g+hp-tau+max(R-dp,hp-tau), p+h)
    lt("97c  A f' g^4 << p h", A+fp+4*g, p+h)
    lt("97d  A f' N^{16 zeta}(rho/R)^8 << p h", A+fp+16*zeta+8*(rho-R), p+h)
    lt("97e  A f' R/b << p h", A+fp+R-b, p+h)
    lt("97f  A f' tau^2 f f' R/rho << p h", A+fp+2*tau+f+fp+R-rho, p+h)
    lt("97g  l f'/J_t^2 << p h^2", ell+fp-2*Jt, p+2*h)
    lt("97h  h' << min(tau, rho/R)", hp, min(tau, rho-R))
    lt("97i  h f' << p h^2", h+fp, p+2*h)
    lt("97j  q/R << h", q-R, h)
    lt("97k  R << h b", R, h+b)
    # F104
    for muname,m in (("narrow",F(0)),("wide",F(1,3)+h+F(2,3)*W)):
        pp=p+m
        lt(f"104a mu_+ N h'^3 f_rho (q/rho) h'/tau << h [{muname}]", m+1+3*hp+frho+q-rho+hp-tau, h)
    um=u0+um_extra
    if level=="outer":
        dd=d; Dd=D
        amark=max(Dd, p+ (F(1,3)+h+F(2,3)*W) +q-2*h, q-h-dd-um)   # D + p_+ q/h^2 + q/(h d u_m)
        lt("104b A f'(h'/tau)(u_m^3 + N h d^2 u_m^4) << p h", A+fp+hp-tau+max(3*um,1+h+2*dd+4*um), p+h)
        lt("104c A f' h' h a_mark/R << p h", A+fp+hp+h+amark-R, p+h)
        lt("104d u_m << 1", um, 0)
    else:
        a1=h  # inner a_mark = a_1 ; a_1 terms checked in F102 ledger
    lt("104e A f' (h')^3/tau << p h", A+fp+3*hp-tau, p+h)
    lt("104f A f' q/R << p h", A+fp+q-R, p+h)
    lt("104g N rho h' q/R << p h", 1+rho+hp+q-R, p+h)
    lt("104h A f' (g h'/tau)(R/d_+ + h'/tau) << p h", A+fp+g+hp-tau+max(R-dp,hp-tau), p+h)
print("ALL OK" if ok else "SOME FAILED")
sys.exit(0 if ok else 1)
