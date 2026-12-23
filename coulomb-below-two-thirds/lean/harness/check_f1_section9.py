"""Weak and thermal scale checks; exact rational endpoints."""
from pathlib import Path
from fractions import Fraction as F
import runpy
src=runpy.run_path(str(Path(__file__).resolve().parents[2]/'Coulomb-739-check.py'))
p=F(100315,10**6)
print("section\tlevel\tbeta\tcomparison\trelation\tgap e(rhs)-e(lhs)\tagrees script")
for beta in [F(7,10),F(739,1000)]:
 res=src['level'](beta,False)
 for name,x,y,key in [
 ("weak residual",p-1,-F(1,2),"weak fluctuation remainder"),
 ("signed flux excess",2*p-1,-F(1,2),"flux, weak error below fluctuations"),
 ("entropy per mark",p-1,0,"entropy per particle"),
 ("cutoff bias",1-2*beta,0,"bias N eps^2"),
 ("thermal GLZ cap",p-1+beta,0,None),
 ("thermal GLZ row loss",p-1,0,None),
 ("average speed tail confidence",p,1,None),
 ("weak CLT remainder",p-F(1,2),0,"weak fluctuation remainder"),
 ]:
    gap=y-x; assert gap>0
    status="not identified" if key is None or key not in res else ("yes: " if res[key][1]==gap else "different margin: ")+key
    print("\t".join(map(str,(9,"weak/thermal",beta,name,"<",gap,status))))
