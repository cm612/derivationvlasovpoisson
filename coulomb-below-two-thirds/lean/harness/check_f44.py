# F44 (recipients of impulse from displaced labels, L2874-3082): scale rows + adversarial scan of the case inequality (gg:partners)
from fractions import Fraction as F
import sys
def e(j): return F(j,10**6)
Pe=e(20069); c=F(10722,10000); E=F(21473,10000); a=F(21413,10000)
xi=F(30,10000); pi=e(100315); d0=e(-217305); b=e(-391223); H=e(-173979); S=e(261000); U=e(-43635)
s2=-S
r=(d0-s2)/Pe          # P^r = d0/s^2
ok=True
def lt(tag,l,rr):
    global ok
    g=rr-l; ok&=g>0
    print(f"  {'ok  ' if g>0 else 'FAIL'} {tag:60s} gap={float(g):.7f}")
print("r =",float(r))
lt("N H b^2 s^2 << d0", 1+H+2*b+s2, d0)
lt("N H b^2 << P^r", 1+H+2*b, r*Pe)
lt("s^2/U_* << d0", s2-U, d0)
lt("b P^{3E} << H", b+3*E*Pe, H)
lt("E_* < r", E, r)
lt("2 xi < r", 2*xi, r)
lt("xi < E_*/3", xi, E/3)
lt("a_* < 2c", a, 2*c)
lt("2c < E_*", 2*c, E)
lt("final mean: N k^2 b^4/H (s^2/d0)^2 P^{4E+4xi} << p", 1+2*pi+4*b-H+2*(s2-d0)+(4*E+4*xi)*Pe, pi)
# case f+g-v >= xi:  (2c-f)_+ - g + max(v, f-g-xi) <= E - xi < r , over f,g in [0,E], 0<=v<=(2f-g)/3, f+g-v>=xi
worst=None; n=60
for i in range(n+1):
    f=E*F(i,n)
    for j in range(n+1):
        g=E*F(j,n)
        vmax=(2*f-g)/3
        if vmax<0: continue
        for k in range(0,21):
            v=vmax*F(k,20)
            if f+g-v<xi: continue
            lhs=max(2*c-f,0)-g+max(v,f-g-xi)
            gap=(E-xi)-lhs
            if worst is None or gap<worst[0]: worst=(gap,float(f),float(g),float(v))
print("  case f+g-v>=xi : min over grid of (E-xi)-LHS =",float(worst[0]),"at (f,g,v)=",worst[1:])
if worst[0]<0: ok=False
# case f+g-v<xi: need 2F < 2r+3g+v with F=max(f,g); and a=H (f+4g<=3xi+o(1)); scan
w2=None
for i in range(n+1):
    f=E*F(i,n)
    for j in range(n+1):
        g=E*F(j,n)
        vmax=(2*f-g)/3
        if vmax<0: continue
        for k in range(0,21):
            v=vmax*F(k,20)
            if not (f+g-v<xi): continue
            Fm=max(f,g)
            gap=2*r+3*g+v-2*Fm
            if w2 is None or gap<w2[0]: w2=(gap,float(f),float(g),float(v))
print("  case f+g-v<xi : min of 2r+3g+v-2F =",float(w2[0]),"at",w2[1:])
if w2[0]<=0: ok=False
print("ALL OK" if ok else "SOME FAILED"); sys.exit(0 if ok else 1)
