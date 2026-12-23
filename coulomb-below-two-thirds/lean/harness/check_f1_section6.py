"""Section 6 independent rational scale proof. Only exponent comparisons."""
from fractions import Fraction as F
from pathlib import Path
import runpy
script=runpy.run_path(str(Path(__file__).resolve().parents[2]/'Coulomb-739-check.py'))
eta=F(1,10**6);zeta=eta/50
p,tau,rho,R,Y,h=(eta*i for i in [100315,-100194,-565751,-501919,-315000,-260880])
q=F(-1);Yv=-F(281,1000);Uv=-F(10,1000);b=-F(90,1000)
A=1+tau+rho;f=1+tau+2*R;g=q+tau-2*R;J=q+rho-2*R
print("section\tlevel\tbeta\tcomparison\trelation\tgap e(rhs)-e(lhs)\tagrees script")
for beta in (F(7,10),F(739,1000)):
    eps=-beta;v=q-eps;S=R-rho+max(A+2*tau+f,p+J)
    res=script['level'](beta,False)
    def test(l,x,y,key=None):
        gap=y-x;assert gap>0,(beta,l,gap)
        status="not identified"
        if key:
            rel,sgap=res[key];assert sgap==gap,(beta,l,key,gap,sgap);status="yes: "+key
        print("\t".join(map(str,(6,"inner",beta,l,"<",gap,status))))
    for l,x,y,key in [
        ("eps<rho",eps,rho,"fine residual"),("rho<R",rho,R,"fine spacing"),("q/eps<tau",v,tau,"jitter cap"),
        ("candidate degree f",f,0,"candidate mean"),("J*<tau",J,tau,None),
        ("pτ grows",0,p+tau,"averaging confidence"),
        ("R<Y",R,Y,"spatial floor"),("Y<Yv",Y,Yv,"spatial ceiling"),("Yv<hUv",Yv,h+Uv,"velocity coverage"),
        ("tau R<Uv",tau+R,Uv,"conditional drift"),("Uv<1",Uv,0,"velocity flat"),
        ("N^4zeta τ²",4*zeta+2*tau,0,"fourth guard"),
        ("N^16zeta τ²g³",16*zeta+2*tau+3*g,0,None),
        ("N^3zeta τ²Y<R",3*zeta+2*tau+Y,R,"small velocity regular"),
        ("N^3zeta τ²Yv Uv³<R",3*zeta+2*tau+Yv+3*Uv,R,"small velocity slow"),
        ("weighted bad triple A N16zeta τ²g³<pτ",A+16*zeta+2*tau+3*g,p+tau,None),
        ("weighted lost pJ<pτ",p+J,p+tau,None),
        ("guard offset",3*zeta+2*tau+R,R,"small velocity offset"),
        ("guard mean q",3*zeta+2*tau+q,R,"small velocity mean"),
        ("guard random",3*zeta+(p+q+3*tau)/2,R,"small velocity random"),
        ("guard fixed",3*zeta+p+q+2*tau-2*Yv,R,"small velocity fixed"),
        ("guard projected",3*zeta+p+q+tau-Y-Uv,R,"small velocity projected"),
        ("tauYv<Uv",tau+Yv,Uv,None),
        ("RN^-3zeta/τ<b",R-3*zeta-tau,b,None),
        ("Nτρ*(ρ/R)^8<pτ",A+8*(rho-R),p+tau,"jitter smooth"),
        ("Nτρ R/b<pτ",A+R-b,p+tau,"jitter velocity"),
        ("pJ*(ρ/R)^8<pτ",p+J+8*(rho-R),p+tau,None),
        ("pJ R/b<pτ",p+J+R-b,p+tau,None),
        ("pJ*q/ρ<τ",p+J+q-rho,tau,"jitter variance loss"),
        ("sqrt(pτ)<pτ",(p+tau)/2,p+tau,None),
        ("v S weighted A part<pτ²",v+R-rho+A+2*tau+f,p+2*tau,"jitter swap"),
        ("v S pJ part<pτ²",v+R-rho+p+J,p+2*tau,None),
        ("depth interval left bound<right bound",max(0,S-p-tau),tau-v,None),
        ("tiny speed threshold fine",A+4*b,p+tau,"slow threshold fine")
    ]:test(l,x,y,key)
