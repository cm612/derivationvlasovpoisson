# F71 (exceptional cover, central/noncentral Bernstein) extra rows not in the frozen script; inner level (section 5 rows are inner only)
from fractions import Fraction as F
import sys
def e(j): return F(j,10**6)
p=e(100315); tau=e(-100194); h=e(-260880); rho=e(-565751); q=F(-1); xi=F(1,10**8)
ok=True
def lt(tag,l,r):
    global ok
    g=r-l; ok&=g>0
    print(f"  {'ok  ' if g>0 else 'FAIL'} {tag:56s} gap={float(g):.7f}")
tstar=-xi+p+2*rho-4*tau; ath=tstar-h
print("t_*",float(tstar),"a_th",float(ath))
lt("N h a_th^2 >> 1  (L4720), as 1 << N h a_th^2", 0, 1+h+2*ath)
lt("N h^2 a_th >> 1  (L4720)", 0, 1+2*h+ath)
lt("q/h << t_*", q-h, tstar)
lt("q h/t_*^2 << 1", q+h-2*tstar, 0)
lt("p t_*^2 << h", p+2*tstar, h)
for y in (h, F(0)):
    for B in (ath, ):
        lt(f"Bernstein exponent N y B^2 >> 1 at y={float(y):.3f}", 0, 1+y+2*B)
        lt(f"Bernstein exponent N y^2 B >> 1 at y={float(y):.3f}", 0, 1+2*y+B)
print("ALL OK" if ok else "SOME FAILED"); sys.exit(0 if ok else 1)
