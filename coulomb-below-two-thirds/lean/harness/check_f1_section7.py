"""Independent exact transcription of §7 display/derived scale conditions.
The source has three grids and several local reuses of symbols.
Exponents below are log_N, strict comparisons compare exact margins.
"""
from fractions import Fraction as F
from pathlib import Path
import runpy
script=runpy.run_path(str(Path(__file__).resolve().parents[2]/'Coulomb-739-check.py'))
eta=F(1,10**6);zeta=eta/50
p,tau,rho,R,Y,hin,din,h1,d1,H,W,ds,h0,bgroup,Ustar=(eta*i for i in
 (100315,-100194,-565751,-501919,-315000,-260880,-370559,-219583,-390269,-173979,-80276,-130440,-217614,-391223,-43635))
q=F(-1);D=-F(1,3);b=-F(9,100);Pbase=-W/4;Um=Ustar-F(10752,10000)*Pbase;hs=-F(252,1000)
u0=-90253*eta;Dp=-350052*eta;sig=-658567*eta
f=1+tau+2*R;g=q+tau-2*R;A=1+tau+rho;J=q+rho-2*R;B=q-2*R
r0=D+p/3;hc=D-2*W/3;dell=60*eta;G=2*zeta+g;L0=F(2,100)
bdry=R-78393*eta
print("section\tlevel\tbeta\tcomparison\trelation\tgap e(rhs)-e(lhs)\tagrees script")
for beta in [F(7,10),F(739,1000)]:
 eps=-beta;s2=q-eps;M=q-2*eps
 for outer,h,d,ell in [(False,hin,din,h1),(True,h1,d1,tau)]:
    res=script['level'](beta,outer);mu=max(0,h-hc);pu=p+mu;dplus=-(1+h)/2;A0=(q+h)/2
    Bs=q-3*d; a0=max(r0,q-2*d);a1=max(h,a0,q-2*d if outer else h+Bs+max(h,ds))
    frho=1+tau+2*rho;feps=1+tau+2*eps;fh=1+h+2*R
    ramp=15295*eta if outer else F(0);hp=h+ramp;ff=fh+ramp;Al=1+ell+rho
    def test(l,x,y,key=None,weak=False):
        gap=y-x
        assert gap>0 or weak and gap==0,(beta,outer,l,gap)
        status="not identified"
        if key:
            rel,sgap=res[key]
            if sgap==gap:status="yes: "+key
            else:status="different margin: "+key+" ("+str(sgap)+")"
        print("\t".join(map(str,(7,"outer" if outer else "inner",beta,l,"<=" if weak else "<",gap,status))))
    # Restart grid and global guard; both path levels.
    row=[
      ("s*²<h",s2,h,"jitter cap"),("h₁<H",h1,H,None),("H<τ",H,tau,None),
      ("h_c'<h_in",D-2*(W-28314*eta)/3,hin,"contact step"),
      ("s*²<h_c'",s2,D-2*(W-28314*eta)/3,"fine omits"),
      ("R≪hb",R,h+b,"short motion"),("tau R≪b",tau+R,b,"velocity shifts"),
      ("h a1 <R/tau",h+a1,R-tau,None),("N τ⁴ρ<p",1+4*tau+rho,p,"fine future marker"),
      ("sqrt(τh)<ph",(tau+h)/2,p+h,"fine displacement"),("p_+<N",pu,1,"weighted signed row loss"),
      ("N dplus³<1",1+3*dplus,0,"annulus packing"),("d<dplus",d,dplus,"physical radius below near radius"),
      ("q/R<h",q-R,h,"marker incidence"),("eps<R_boundary",eps,bdry,"boundary scale eps"),
      ("Rh/tau<R_boundary",R+h-tau,bdry,"boundary scale h"),("qτ/R<R_boundary",q+tau-R,bdry,"boundary scale g"),
      ("N R_boundary²<ph",1+2*bdry,p+h,"boundary charge"),("h qτ/R<d²",h+q+tau-R,2*d,"past scale"),
      ("R≪h",R,h,"past speed"),
      ("h′<τ",hp,tau,"ramp scale"),("h′<rho/R",hp,rho-R,"ramp density"),
      ("h f′≪ph²",h+ff,p+2*h,"ramp current"),("ell f′/Jt²≪ph²",ell+ff-2*ramp,p+2*h,"marker variance"),
      ("A f′ (h′)^2",A+ff+2*hp,p+h,"marker repeated"),
      ("A f′ g h′/τ R/dplus",A+ff+g+hp-tau+R-dplus,p+h,"marker extra"),
      ("A f′ g (h′/τ)^2",A+ff+g+2*(hp-tau),p+h,"marker extra2"),
      ("A f′ g⁴",A+ff+4*g,p+h,"marker heavy"),
      ("A f′ N16ζ (ρ/R)^8",A+ff+16*zeta+8*(rho-R),p+h,"marker smooth"),
      ("A f′ R/b",A+ff+R-b,p+h,"marker velocity"),
      ("A f′ τ² f f′ R/ρ",A+ff+2*tau+f+ff+R-rho,p+h,"marker swap"),
      ("pJ*≪ph",p+J,p+h,None),
      ("N rho h′q/R≪ph",1+rho+hp+q-R,p+h,"ramp boundary"),
      ("A f_h g⁴",A+fh+4*g,p+h,None),
      ("N rho N12ζ τ²g³<p",1+rho+12*zeta+2*tau+3*g,p,"tail early"),
      ("D_y q/z<h worst constant",s2,h,"fine omits"),
      ("D_y q/z<h worst dense",1+4*tau+h+rho-p,h,"fine future marker"),
      ("large-source count mean hτ³",h+3*tau,0,None),
      ("arbitrary derivative",mu+M+q+tau+(1+tau+feps)/2,h,"arbitrary derivative"),
      ("arbitrary qM",mu+q+M,h,"arbitrary cap"),("arbitrary τ³",mu+3*tau,h,"arbitrary absolute"),
      ("omitted dense F_z q/z",mu+1+3*h+frho+q-rho,h,"omitted target charge wide"),
      ("omitted sparse columns",mu+M+tau+h+q-3*h,0,"omitted sparse"),
      ("omitted dense columns",mu+q-2*rho+tau+h+q-3*h+1+3*h+frho,0,"omitted sparse"),
      ("weighted derivative mean",R+h,A0,"weighted derivative mean"),("mean row bias",h+d,A0,"mean row bias"),
      ("p sqrt(h/p)<Nh dplus",(p+h)/2,1+h+dplus,"transfer degree"),
      ("pM²<τ³/ε²",p+2*M,3*tau-2*eps,"transfer weighted variance"),
      ("matrix dense τ h^2 sqrt h τ^(5/2)/ε",7*tau/2+5*h/2-eps,p+h,"transfer matrix dense"),
      ("sparse incidence",tau+h+M+(h-p)/2,0,"sparse incidence"),
      ("sparse mate",1+2*tau+3*h+dplus,p+h,"sparse mate"),
      ("sparse disjoint",1+4*tau+3*h+dplus,p+h,"sparse disjoint"),
      ("h²B*<τ²",2*h+Bs,2*tau,"sparse repeated impulse"),
      ("matrix heavy fixed a1",3*h+Bs+a1,A0,None),
      ("matrix deterministic",1+4*tau+3*h+a1,p+h,None),
      ("near repeated suffix",1+3*tau+q,p+h,"transfer repeated suffix"),
      ("near repeated past",1+2*tau+q+2*h-R,p+h,"transfer repeated past"),
      ("L0 τ²≪1",L0+2*tau,0,"transfer middle tau"),("L0 fρ≪1",L0+frho,0,"transfer middle degree"),
      ("middle deletion",mu+1+3*h+frho+L0+q-rho,h,"transfer middle deletion"),
      ("omitted dense condition",max(0,M-L0)+3*tau+mu+max(q-2*d,h),0,None),
      ("marker charge omitted",mu+1+3*hp+frho+q-rho+hp-tau,h,"ramp omissions"),
      ("marker field variation",A+ff+3*hp-tau,p+h,None),
      ("marker direct q/R",A+ff+q-R,p+h,None),
      ("marker weights cap",hp-tau,0,None),
      ("multiplier uniform",Al+f+4*G-dell,p+h,"multiplier uniform"),
      ("D_ell ha1<R/τ",dell+h+a1,R-tau,None),
      ("D_ell R<hg",dell+R,h+g,"multiplier time"),
      ("D_ell^5G³<1",5*dell+3*G,0,"multiplier speed"),
      ("multiplier repeated",Al+fh+2*dell+4*G,p+h,"multiplier repeated"),
      ("multiplier direct",1+rho+dell+R+g+f+4*G,p+h,"multiplier direct"),
      ("multiplier fourth",Al+f+4*G+fh+2*dell+2*g,p+h,"multiplier three"),
      ("N τ f(RG)^2<1",1+tau+f+2*(R+G),0,None),
    ]
    for l,x,y,key in row:test(l,x,y,key)
    # Weighted exterior concentration, independently split bulk and atom.
    for name,mass in [("current",1+h),("transfer",1+3*tau)]:
        test("mass "+name,p+B,mass,"mass "+name)
        test("envelope bulk "+name,pu+q+h+mass,A0+mass,"envelope "+name+"bulk")
        test("envelope atom "+name,pu+q+h+p+B-2*dplus,A0+mass,"envelope "+name+"atom")
        test("variance bulk "+name,pu+h+mass,mass,"variance "+name+"bulk")
        test("variance atom "+name,pu+h+p+B-dplus,mass,"variance "+name+"atom")
        test("repeat cap "+name,p+B+q+h-2*dplus,mass+q-dplus,"diagonal "+name)
    if not outer:
        Lt=2*h1-tau;cr=dplus-F(11500,10**6);dc=2*h+q-2*cr
        for l,x,y,key in [
            ("inner propagation exterior",1+3*tau+Lt+A0,p+h,"transfer exterior time"),
            ("inner propagation near",1+3*tau+Lt+h+dplus,p+h,"transfer near time"),
            ("inner heavy transfer",1+4*tau+A0+2*h+Bs,p+h,"transfer inner heavy"),
            ("R<current r",R,cr,"current cutoff lower"),("current r<d",cr,d,"current cutoff upper"),
            ("r0<q/r²",r0,q-2*cr,"current max"),("current shift<rho",dc,rho,"current shift"),
            ("current shift/h<b",dc-h,b,"current speed"),("current omitted",1+3*h+cr,p+h,"current omitted"),
            ("current frozen",1+3*h+R,p+h,"current frozen"),
            ("current incidence",h+R+M+q-3*cr,0,"current frozen incidence"),
            ("current variance",M+dc+1+2*h+q-cr,p+2*h,"current variance"),
            ("current mean score",1+h+rho+R-b,p+h,"current mean score"),
            ("current mean smooth",1+h+rho+8*(rho-R),p+h,"current mean smooth"),
            ("slow omitted",1+rho+4*b,p,"slow threshold fine"),
            ("current geom mass",p+B,1+h,None),
        ]:test(l,x,y,key)
    else:
        hm=h-14200*eta;um=u0+27000*eta
        for l,x,y,key in [
            ("h_c<h_in",hc,hin,"tiny inner wide"),("d<d_in",d,din,"tiny local radius"),
            ("h²<d",2*h,d,None),("h_in<h_m",hin,hm,"aux length"),("D'<h_m u0",Dp,hm+u0,"aux speed"),
            ("h_m³<pd²",3*hm,p+2*d,"aux drift"),("h³ h_in<p d² h_m",3*h+hin,p+2*d+hm,"outer cumulative drift"),
            ("h^2 B*<1",2*h+Bs,0,"local matrix"),("h_in H<d",hin+H,d,"inheritance"),
            ("h s²/Um<d",h+s2-Um,d,"piecewise affine, first visit"),
            ("h² s²/h_s<d",2*h+s2-hs,d,None),
            ("H h_in/d<1",H+hin-d,0,None),
            ("eps<sigma",eps,sig,"tiny lower eps"),("sigma<d",sig,d,"tiny cap"),
            ("d<D'<D",d,Dp,"tiny Dp lower"),("D'<D",Dp,D,"tiny Dp upper"),("D'<h u0",Dp,h+u0,"tiny speed"),
            ("h²a1<sigma",2*h+a1,sig,None),("h_m²a1_m<sigma",2*hm+max(hm,a0,q-2*d),sig,None),
            ("N²h⁴sigma²",2+4*h+2*sig,0,"tiny hball"),
            ("N²hε²u0⁴",2+h+2*eps+4*u0,p,"tiny violations"),
            ("N³h²ε²d²u0⁴",3+2*h+2*eps+2*d+4*u0,p,"tiny violations triple"),
            ("tiny degree",1+h+2*Dp+4*u0,0,"tiny degree"),
            ("h q/(d u0)≪eps",h+q-d-u0,eps,None),
            ("h² q/D'²<eps",2*h+q-2*Dp,eps,None),
            ("h²r0<eps",2*h+r0,eps,"tiny bootstrap far"),("p_+q<eps",pu+q,eps,"tiny bootstrap omitted"),
            ("pD<h",p+D,h,"sum marker far clip"),("um<1",um,0,"marker speed"),
            ("marked slow charge",A+ff+hp-tau+3*um,p+h,"marker repeated charge"),
            ("marked fourth charge",A+ff+hp-tau+1+h+2*d+4*um,p+h,"marker fourth charge"),
            ("marked fourth degree",1+h+2*d+4*um,0,"marker fourth degree"),
            ("marked far exterior",A+ff+hp+h+D-R,p+h,None),
            ("marked omitted",A+ff+hp+h+pu+q-2*h-R,p+h,None),
            ("marked near",A+ff+hp+q-d-um-R,p+h,None),
        ]:test(l,x,y,key)
        # Signed propagation §7. Only outer h,d. Lambda and Gamma distinct.
        lam=108759*eta;gam=108819*eta;r=dplus-lam;T0=gam+A0;Delta=tau+T0
        P=1+4*tau+A0;target=A0-lam;bulk=1+3*tau;n=1+f;y0=-F(9,100);gamma0=-F(1,100);Z0=q+h-r-gamma0
        for l,x,y,key in [
            ("P/lambda",P-lam,p+h,"signed main"),("R<r",R,r,"signed cut"),("q/eps<h",s2,h,"signed signed cap"),
            ("near cap",p+(h-p)/2,1+h+r,"signed near cap"),
            ("hR<A0/λ",h+R,target,"signed hats mean"),("hq<A0/λ",h+q,target,"signed hats mean bias"),
            ("τ²<bulk target",2*tau,bulk+target,"signed repeat one"),("q/h<target",q-h,target,"signed repeat two"),
            ("qh/T0<target",2*A0-T0,target,"signed tail"),
            ("far variance cap",(p+q+2*h-y0)/2,T0,None),("far sup cap",p+q+h-2*y0,T0,"signed split max"),
            ("positive tail row",R-y0+T0,target,"signed tail pos"),
            ("weighted ignored pB qh/r²",p+B+q+h-2*r,bulk+target,"signed incidence"),
            ("envelope bulk",pu+q+h+bulk,bulk+target,"signed envelope bulk"),
            ("envelope atom",pu+q+h+B-2*r,bulk+target,"signed envelope atom"),
            ("variance bulk",pu+h+bulk+2*y0+2*lam,bulk,"signed variance bulk"),
            ("variance atom",pu+h+B-r+2*lam,bulk,"signed variance atom"),
            ("Z0/r small",Z0-r,0,"signed matrix new speed"),
            ("excluded near count",2+h+2*Z0+2*(Z0-r),p,"signed matrix new tube"),
            ("heavy far impulse τ^4 γ0 r/h²",4*tau+gamma0+r-2*h,p+h,"signed matrix new"),
            ("heavy far impulse τ³ γ0",3*tau+gamma0,p+h,"signed matrix new2"),
            ("heavy count p q/r³",p+q-3*r,1,"signed matrix count"),
            ("h³a1<target",3*h+a1,target,None),
            ("τ⁴a1<ph",4*tau+a1,p+h,None),
            ("τ³h²a1/r<ph",3*tau+2*h+a1-r,p+h,None),
            ("Δ<ρ",Delta,rho,"signed suff shift"),("Δ<R",Delta,R,None),("T0<b",T0,b,None),
            ("P N4ζ (ρ/R)^2",P+4*zeta+2*(rho-R),p+h,"signed signed mean"),
            ("P g τ A0 /R",P+g+tau+A0-R,p+h,"signed suff linear"),
            ("p ≪ n τ²f",p,n+2*tau+f,"signed degree B"),
            ("p ≪ n τ²g",p,n+2*tau+g,"signed degree C"),
            ("τ²<g",2*tau,g,"signed degree D"),
            ("M Δ P g/Γ",M+Delta+P+g-gam,p+2*h,"signed signed variance"),
            ("v restoration first",s2+P+2*zeta+f,p+2*h,"signed shift prop"),
            ("v restoration second",s2+P+R-eps+2*tau+f,p+2*h,"signed shift joint bulk"),
        ]:test(l,x,y,key)
        for mass,m in [(1+3*tau,1),(1+3*tau+g,2),(1+3*tau+f,1),(1+5*tau+f,1)]:
            for l,x,y in [("weight atom",pu+m*gam+B,mass),("weighted incidence",pu+(m-1)*gam+A0+y0,0),("weighted variance",pu+(2*m-2)*gam+h+2*y0,0),
                ("repeat mean", (m-1)*T0+q-tau-g,m*A0),("repeat overlap",T0+h-tau,A0)]:
                test(f"weighted impulse {mass} m={m} "+l,x,y)
