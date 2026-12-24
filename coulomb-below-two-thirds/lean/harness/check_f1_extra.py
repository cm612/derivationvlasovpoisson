"""Three exact scale conditions that are not rows of the frozen script Coulomb-739-check.py (which stays frozen).
 (1),(2) L4720: N h a_th^2 >> 1 and N h^2 a_th >> 1, a_th = t_*/h, t_* = N^{-xi} p rho^2/tau^4 (inner level, rho = fine scale);
 (3) F110 (L9461-9590): s_*^2 S << p h^2, S = P (N^{2 zeta} f + (R/eps) tau^2 f), P = N tau^4 sqrt(qh) (outer level).
The frozen script is read through runpy (as in check_f1_section7.py) only to cross-check related existing rows.
Exit 0 iff all gaps are positive and the cross-checks agree. Output rows are in the F1-SCALES.tsv format."""
from fractions import Fraction as F
from pathlib import Path
import runpy, sys
script=runpy.run_path(str(Path(__file__).resolve().parents[2]/'Coulomb-739-check.py'))
eta=F(1,10**6); zeta=eta/50; xi=eta/100
p,tau,rho,R,hin,h1=(eta*i for i in (100315,-100194,-565751,-501919,-260880,-219583))
q=F(-1)
ok=True
print("section\tlevel\tbeta\tcomparison\trelation\tgap e(rhs)-e(lhs)\tagrees script")
for beta in (F(7,10),F(739,1000)):
    eps=-beta
    # inner level, section 5
    res=script['level'](beta,False)
    h=hin
    tstar=-xi+p+2*rho-4*tau; ath=tstar-h
    rows=[("cover Bernstein N h a_th^2 >> 1 (L4720)",0,1+h+2*ath),
          ("cover Bernstein N h^2 a_th >> 1 (L4720)",0,1+2*h+ath)]
    for name,l,r in rows:
        gap=r-l; ok&=gap>0
        print("\t".join(map(str,(5,"inner",beta,name,"<",gap,"no: check_f1_extra.py"))))
    # cross-check: frozen row "marked edge count" is q h/t_*^2 << 1
    key="marked edge count"
    if key in res: 
        sg=res[key][1]; mine=-(q+h-2*tstar)
        if sg!=mine: ok=False; print("CROSS-CHECK FAILED",key,sg,mine)
    # outer level, section 7
    res=script['level'](beta,True)
    h=h1; f=1+tau+2*R
    A0=(q+h)/2; P=1+4*tau+A0
    s2=q-eps
    S=P+max(2*zeta+f, R-eps+2*tau+f)
    gap=(p+2*h)-(s2+S); ok&=gap>0
    print("\t".join(map(str,(7,"outer",beta,"s_*^2 S<<p h^2 (F110 restoration price)","<",gap,"no: check_f1_extra.py"))))
    for key,mine in (("signed cap",-(s2-h)),):
        k=[x for x in res if x.endswith(key)]
        if k and res[k[0]][1]!=mine: ok=False; print("CROSS-CHECK FAILED",key)
print("ALL OK" if ok else "SOME FAILED"); sys.exit(0 if ok else 1)
