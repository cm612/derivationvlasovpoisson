"""Exact independent exponent transcription of §5; middle radius rho, not physical eps."""
from fractions import Fraction as F
from pathlib import Path
import runpy
script=runpy.run_path(str(Path(__file__).resolve().parents[2]/'Coulomb-739-check.py'))
eta=F(1,10**6); xi=eta/100
p,h,d,tau,rho,W,ds=(eta*j for j in (100315,-260880,-370559,-100194,-565751,-80276,-130440))
q=F(-1);D=-F(1,3);R1=-F(1,5);s2=q-rho;M=q-2*rho;hc=D-2*W/3;mu=h-hc;pu=p+mu;r0=D+p/3;a0=max(r0,q-2*d);E=h+a0
ts=-xi+p+2*rho-4*tau;ath=ts-h;rc=xi/2+3*tau-p;lo=2*rho-rc;G=max(0,1+3*h);Q=3*tau-p-rho;Bmax=max((p+q-h)/2,p+q-2*h);B=q-3*d;B0=q-h-2*d;A=max(0,1+2*h+max(h,a0,h+B+max(h,ds)));b0=q+h-2*d
print("section\tlevel\tbeta\tcomparison\trelation\tgap e(rhs)-e(lhs)\tagrees script")
for beta in (F(7,10),F(739,1000)):
    eps=-beta; om=max(0,(5*h+2*q-p-6*eps)/4);C=max((1+3*h)/2,p+om+max(a0,h));res=script['level'](beta,False)
    def test(l,x,z,key=None,weak=False):
        gap=z-x
        assert gap>0 or weak and gap==0,(beta,l,gap)
        status="not identified"
        if key:
            rel,sgap=res[key]
            assert sgap==gap,(beta,l,gap,key,sgap)
            status="yes: "+key
        print("\t".join(map(str,(5,"inner",beta,l,"<=" if weak else "<",gap,status))))
    for l,x,z,key in [
        ("p tau grows",0,p+tau,"averaging confidence"),("outer pq/R²",p+q-2*tau,0,None),
        ("mid GLZ sqrt",(p-tau)/2,p,"averaged GLZ square root"),("mid op",p+tau,p,"averaged GLZ operator"),
        ("mid row",3*p/2+(q-tau)/2,p,"averaged GLZ row"),
        ("mid sup",2*p+s2-tau,p,None),("primitive omitted p² shat²",2*p+s2,p+tau,None),
        ("near s²",mu+s2,h,"inner primitive shell"), # compare alternative labels below
        ("near τR1",mu+tau+R1,h,None),("far row variance",mu+(p+q+tau)/2,h,None),
        ("far row omitted",mu+pu+q-R1,h,None),
        ("tiny shell",2+q-2*eps-5,p+h,"smallest shell remainder"),
        ("B0 grows",0,B0,None),("matrix absorb (h/d)sqrt(h/p)",h-d+(h-p)/2,0,None),
        ("N tau h²",0,1+tau+2*h,"weighted visits time scale"),
        ("w all first",max(C,A)+2*tau,p,None),("w all second",A+s2+tau,p+h,None),
        ("w all third",d-h+B+3*(h+tau)/2,p+rho,None),
        ("w all fourth",max(q-2*d,h)+M+tau,0,None),
        ("central overhead",0,Q,"central overhead"),("lower endpoint",-5,lo,"lower endpoint"),("lower vs rho",lo,rho,"lower endpoint vs core"),
        ("rho<rc",rho,rc,"upper endpoint vs core"),("rc<h",rc,h,"upper endpoint"),
        ("mu tau rc",mu+tau+rc,h,None),("q/h<t*",q-h,ts,"threshold vs remote impulse"),
        ("qh/t*²",q+h-2*ts,0,"marked edge count"),("p t*²<h",p+2*ts,h,None),
        ("Q*(h/τ)^3",Q+3*(h-tau),0,"marked edge location"),
        ("mu Mτ t*",mu+M+tau+ts,h,None),("mu qτ/rc² E",mu+q+tau-2*rc+E,h,None),("mu τ² E",mu+2*tau+E,h,None),
        ("Mτ E",M+tau+E,h,None),("G τrc",G+tau+rc,h,None),("G τ²E",G+2*tau+E,h,None),("G τ²t*",G+2*tau+ts,h,None),
        ("backward residual",M+tau+4*h,p+h,"backward quadratic remainder"),
        ("near clip projection physical",h+2*eps,ts,None),("near clip self",h+q,ts,"near clip, self subtraction"),("near sampled centring",p+q+2*h,ts,"near clip, sampled centring"),
        ("far grid variance",0,1+h+2*ath,"far row, grid variance"),("far grid maximum",0,1+2*h+ath,"far row, grid maximum"),
        ("near cap hd",h+d,ts,"near row cap"),("sqrt(qh)<t*", (q+h)/2,ts,None),
        ("p b0²<h",p+2*b0,h,"marked edge squares"),
        ("near squares Nh²d²<h",1+2*h+2*d,h,"integrated bias"),
        ("cap small shell",max(s2,tau+R1,max(M+tau,2*tau)+max(ts,E)),h,None),
        ("cap large shell",max(q+tau-2*R1,2*tau)+max((h-p)/2,ts,E),h-mu,None),
        ("linear conditional variance",h+M+3*tau,p+2*h,"linear conditional variance, supremum"),
        ("linear conditional mean part",h+4*tau,p+2*h,"linear conditional variance, mean"),
        ("mu far Bmax",mu+max(M+tau,2*tau)+Bmax,0,None),
        ("central Gram extra p(shat²+τrc)²",p+2*max(s2,tau+rc),p+2*h,None),
        ("central cover exceptional U",G+tau+rc,h,None),
        ("central cover exceptional grad",G+2*tau+max(ts,E),h,None),
        ("cube first sqrt p q",p+h-ath+(p+q)/2,0,None),
        ("cube first pq/h",p+h-ath+p+q-h,0,None),
        ("cube first pq",p+h-ath+p+q,0,None),
        ("cube first (pq)²/h³",p+h-ath+2*(p+q)-3*h,0,None),
        ("cube second pq/a_th²",p+q-2*ath,0,None),
        ("cube second pq/a_th",p+q-ath,0,"threshold vs mean"),
    ]:
        if key not in res:key=None
        test(l,x,z,key)
    # Piecewise shell majorants: endpoints and core, ell≥r/τ.
    # Strict noncentral quadratic bound actually uses explicit N^-xi/2 threshold;
    # at the exact boundary Qr=N^-xi/2 the same positive gap remains.
    for name,r in [("minimum",F(-5)),("low",lo),("core",rho),("high",rc),("maximum",tau)]:
        ar=max(r,rho);ell=r-tau;m=1+tau+2*r;U=q+r-2*ar;Qr=3*tau+r-p-2*ar;kap=-xi-Qr;tc=kap+ell;alpha=q+h-2*ell;bc=q+h-ell-tc
        for l,x,z in [
            ("maximum work",U,s2),("mean work",U+m,2*tau),("gradient",U-ell,M+tau),("mean gradient",U+m-ell,2*tau),
            ("Gram supremum",2*(U-ell)+m,M+3*tau),("Gram mean",2*(U+m-ell),4*tau),
            ("quadratic mean",U+m-2*ell,3*tau-rho)
        ]: test(name+" shell "+l,x,z,name+" shell, "+l,weak=True)
        if name!="core":test(name+" noncentral boundary quadratic",h+U+m-2*ell,p+h,name+" shell, noncentral quadratic")
        if name in ("minimum","maximum"): continue
        test(name+" t_c≥t*",ts,tc,name+" shell, cutoff",weak=True)
        test(name+" kappa<1",kap,0,name+" shell, small row")
        for l,term in [("cubic",kap),("overlap",3*(h-tau)),("two edges",bc)]:
            test(name+" "+l,1+U+m+alpha+term,p+h,name+" shell, "+l)
        test(name+" cond variance",2*U+m+h-2*ell,p+2*h,name+" shell, conditional variance")
        test(name+" incidence",p+U,p+h,name+" shell, incident bound")
