"""Independent exponent transcription of Part F §3. No Lean code.
Run from any directory. Emits exact margins as TSV; compares identical
formulae with the frozen certificate where label is specified.
Constants (including factor 2, ceilings) and fixed logs excluded.
"""
from fractions import Fraction as F
from pathlib import Path
import runpy, sys
source = Path(__file__).resolve().parents[2] / 'Coulomb-739-check.py'
script = runpy.run_path(str(source))
eta = F(1, 10**6)
p,H,W,Wr,d0,b,h0,ds,bs,U,h,d = [eta*j for j in
    (100315,-173979,-80276,-86549,-217305,-391223,-217614,-130440,-304358,-43635,-260880,-370559)]
P = -W/4
c,a,E,l = (F(j,10000) for j in (10722,21413,21473,10752))
xi = F(3,1000)
nu=6*eta
hs=F(-252,1000)
R1=nu+W
sup=W-nu-p/2
R0=nu+p+2*sup-Wr
Rmax=R0+nu
Rflat=R1-nu/4
bm,Ba,BE,Um,dm,DE,Da,he=(b+l*P,b+a*P,b+E*P,U-l*P,d0+l*P,d0+E*P,d0+a*P,h0-a*P)
rm=1+H+2*b+4*U
rs=rm-2*l*P
print("section\tlevel\tbeta\tcomparison\trelation\tgap e(rhs)-e(lhs)\tagrees script")
for beta in (F(7,10),F(739,1000)):
    s2=beta-1
    s=s2/2
    eps=-beta
    q=-1
    res=script['level'](beta,False)
    def test(label,left,right,match=None,weak=False):
        gap=right-left
        assert gap>0 or weak and gap==0, (beta,label,gap)
        status="not identified"
        if match:
            rel,sgap=res[match]
            assert sgap==gap,(beta,label,gap,match,sgap)
            status="yes: "+match
        print("\t".join(map(str,(3,"inner",beta,label,"<=" if weak else "<",gap,status))))
    # Source L766-785; maxima split into separate monomials.
    for name,x,y,match in [
        ("h<H",h,H,None),("H<Wr",H,Wr,"regular speed vs phase width"),("Wr<W",Wr,W,None),
        ("NH3Wr6",1+3*H+6*Wr,0,"group test one"),("d<D",d,-F(1,3),None),("b<D",b,-F(1,3),None),
        ("bm<Ba",bm,Ba,"medium threshold"),("Ba<BE",Ba,BE,"dynamic threshold"),("BE<bs",BE,bs,"primary versus secondary"),
        ("bs<he",bs,he,"secondary flight"),("he<HWr",he,H+Wr,"flight vs block"),("Nh0b2",1+h0+2*b,0,"primary count"),
        ("d0<s",d0,s,None),("s<ds",s,ds,"secondary speed separation"),("ds<Wr",ds,Wr,"secondary speed vs reference"),
        ("dm<DE",dm,DE,"medium below last exposure"),("DE<ds",DE,ds,None),("ds<Um",ds,Um,"intermediate speed"),
        ("s2/d0<U*",s2-d0,U,"primary threshold"),("Wr<U*",Wr,U,"group separation"),
        ("bs<H Um",bs,H+Um,"secondary mesh"),("Ba<H Um",Ba,H+Um,"intermediate width"),
        ("H2 U*<ds",2*H+U,ds,"relative drift"),("H d0<b",H+d0,b,"primary radius"),("H ds<bs",H+ds,bs,"secondary drift"),
        ("ds P^E<U*",ds+E*P,U,"speed group"),("rho_m",rm,0,"trigger medium"),("rho_s",rs,0,"trigger secondary"),
        ("Nh0bm2 rho_m",1+h0+2*bm+rm,0,"group volume medium"),("Nh0bs2 rho_s",1+h0+2*bs+rs,0,"group volume secondary"),
        ("H bs<d0",H+bs,d0,"pre-entry variation, slow radius"),("H sqrt(pq/b)<d0",H+(p+q-b)/2,d0,"pre-entry variation, Bernstein variance"),
        ("H pq/b2<d0",H+p+q-2*b,d0,"pre-entry variation, Bernstein maximum"),
        ("s2/U*<d0",s2-U,d0,"primary threshold"),("s2H/h0<d0",s2+H-h0,d0,"regular impulse, later visits"),
        ("s2/Wr<Da",s2-Wr,Da,"first mixed visit"),("s2H/he<Da",s2+H-he,Da,None),
        ("Da<H",Da,H,None),("NHbs2Um4",1+H+2*bs+4*Um,0,"secondary edges"),
        ("s2<hs",s2,hs,"floor impulse"),("hs<h0",hs,h0,"floor length"),("Nhs3ds2",1+3*hs+2*ds,0,"floor count"),
        ("HP^E<1",H+E*P,0,"time group"),("NHbs2U4<P^2l",1+H+2*bs+4*U,2*l*P,"secondary shadow"),
    ]: test(name,x,y,match)
    # Sparse action L795-1217, including endpoints of all piecewise scales.
    def n(V): return -nu+V-sup+2*max(V,R1)-W-R0
    def hv(V): return H+min(0,R1-V)
    test("eps <= H Wr",eps,H+Wr,weak=True)
    test("kq/(H Wr3)<=N^-nu",p+q-H-3*Wr,-nu,weak=True)
    test("s<=s_up",s,sup,weak=True)
    test("N^2nu W<R0",2*nu+W,R0,None)
    test("W<Rflat",W,Rflat)
    test("Rflat<R1",Rflat,R1)
    test("R1<R0",R1,R0)
    test("(W/Wr)^3<sqrt p",3*(W-Wr),p/2,None)
    test("1<n(Wr)",0,n(Wr))
    for name,V in [("group",Wr),("switch",R1),("maximum",Rmax)]:
        test("n(V) capacity "+name,n(V),p,"adaptive capacity "+name)
        test("H/HV<n(V) "+name,H-hv(V),n(V),"adaptive occupancy "+name)
        test("NH HV² V^6<n(V) "+name,1+H+2*hv(V)+6*V,n(V),"adaptive volume "+name)
        test("s² n(V)/V²<=N^-nu "+name,s2+n(V)-2*V,-nu,weak=True)
    for name,V in [("group",Wr),("flat",Rflat),("switch",R1)]:
        test("s n(V)/V<=N^-nu "+name,s+n(V)-V,-nu,weak=True)
        test("s² n(V)/(Wr V)<=N^-nu "+name,s2+n(V)-Wr-V,-nu,weak=True)
    test("s_up R0²/(Wr W R1)<1",sup+2*R0-Wr-W-R1,0)
    test("k s_up²/(Wr R0) R1²/Rflat²<1",p+2*sup-Wr-R0+2*(R1-Rflat),0)
    # Product geometry and physical guard exponents, L1220-1947.
    for name,x,y,match in [
        ("NH BE²U⁴",1+H+2*BE+4*U,0,"broad trigger"),("bP^2E<H U*",b+2*E*P,H+U,"dynamic meshes"),
        ("B_a³<h0 bm²",3*Ba,h0+2*bm,None),("bs<h0",bs,h0,None),
        ("H³ U*<b",3*H+U,b,"relative motion"),("h_e B_a²<h0 bm²",he+2*Ba,h0+2*bm,"dynamic tube"),
        ("b<h0 Um",b,h0+Um,"shadow speed separation"),("shadow regular",1+h0+2*bm+3*U,0,"shadow regular"),
        ("shadow regular fast",1+h0+2*b+U,0,"shadow fixed"),("shadow ball",1+3*Ba+3*U,0,"shadow volume"),
        ("mixed additional witness",1+h0+2*bm+rs+1+H+2*bs+4*U,0,None),
        ("N h_e B_a² U*³",1+he+2*Ba+3*U,0,None),("N h_e b²P^a",1+he+2*b+a*P,0,"primary count"),
        ("H B speed",H,Um,"shadow duration"),("D_E<s",DE,s,"primary velocity"),
        ("H² D_E<d0",2*H+DE,d0,"primary group drift"),("s²/Um<dm",s2-Um,dm,"shadow medium"),
        ("s²H<b",s2+H,b,"regular restart"),("N eps³<1",1+3*eps,0,"occupation outside unit radius"),
        ("H<h_s? no: s²<h_s",s2,hs,"floor impulse"),
    ]: test(name,x,y,match)
    # Stress rescaling and entry closure.
    for name,x,y,match in [
        ("k lambda<-Delta",p+s2-2*W,-4*eta,"stress smallness"),("k<T*",p,H+W-eps,"stress removal times"),
        ("T*<sqrt N",H+W-eps,F(1,2),"stress time ceiling"),
        ("N^delta sqrt k Ws<W²",eta+p/2+W+s,2*W,"stress continuation"),
        ("Y/k<H",DE,H,"ordinary velocity at entry"),("Y/k<ds",DE,ds,None),
        ("a<2c",a*P,2*c*P,"upper threshold"),("2c<E",2*c*P,E*P,"final exposure"),
    ]: test(name,x,y,match)
    # Mixed, including both endpoints of restricted affine range.
    for tag,cut,rad,Jstar in [
        ("medium",a*P,b+a*P/2,F(0)),("secondary",a*P,bs,F(0)),
        ("unrestricted",2*c*P,b+c*P,F(0)),
        ("restricted initial",2*c*P,b+c*P,-P*F(30,10000)/2),
        ("restricted final",2*c*P,b+c*P,-P*F(7188,10000)/2)]:
        time=h0-cut; ratio=time-rad
        for name,x,y in [
            ("radius",rad,time),("trajectory",time,H+Wr),("velocity",ratio+3*W/2,0),("drift",ds+ratio,0),
            ("pressure",p+2*ratio+(q+W-H)/2,0),("free derivative",time+ratio,0),
            ("reference acceleration",time,2*Wr),("angular derivative",eta+p/2+2*W+s+3*ratio+time+Jstar,H),
            ("full interval cost",H+s2-time,d0+cut),("first impulse",s2-Wr,d0+cut)
        ]:
            match=None if tag=="restricted initial" else "mixed "+tag+" "+name
            # angular derivative has script's reciprocal J on rhs, same margin.
            test("mixed "+tag+" "+name,x,y,match)
    # Refinement and separated lists L2610-2873. Check g endpoints; all affine before min/max.
    for g,v1,t1,v2,t2 in [(c,F(32434,10000),F(30,10000),F(30,10000),F(25397,10000)),(E,F(29040,10000),F(3425,10000),F(7188,10000),F(29216,10000))]:
        theta1,theta2=H-P*t1,H-P*t2
        J=P*(t2/3-F(1,1000))
        sep=H+P*(c-g)
        R=-P*v1; Uc2=-P*v2
        for name,x,y,match in [
            ("J grows",0,J,f"narrow growth {g}"),("J³<P^T2",3*J,P*t2,f"narrow slabs {g}"),
            ("eps/s<theta2",eps-s,theta2,f"narrow length {g}"),("J s<W",J+s,W,f"narrow rate {g}"),
            ("BE J<theta2W",BE+J,theta2+W,f"narrow coverage {g}"),
            ("restricted aperture",b+g*P,b+c*P+3*P*v2/2,None),
            ("restricted cap",b+g*P,h0-2*c*P,None),("H²<separation",2*H,sep,None),
            ("forest rate",1+p+s2+3*H+2*W-d0-2*P*t2-3*P*v1-2*J,2*c*P,f"forest mean {g}"),
            ("first width",theta1+W,2*R,f"width at exposure {g} slot 1"),("second width",theta2+W,2*Uc2,f"width at exposure {g} slot 2"),
            ("first list length",p+s2+P*t1-d0-c*P-R,p,f"list length at exposure {g} slot 1"),
            ("second list length",p+s2+P*t2-d0-g*P-Uc2,p,f"list length at exposure {g} slot 2"),
            ("capacity mean",1+2*p+2*(s2-d0)+3*H+4*W-2*J+P*(-2*(t1+t2)-c-g+3*(g-c)),p,f"capacity mean {g} 0 0"),
        ]:
            # some equivalent script comparisons have multiplied exponent; omit exact equality then.
            test(f"{g} "+name,x,y,match)
    # Displaced lists and localization; r is exponent in base P, not log_N.
    r=(d0-s2)/P
    for name,x,y,match in [
        ("r>E-xi",(E-xi)*P,r*P,"width"),("2xi<r",2*xi*P,r*P,"demand"),
        ("NHb²s²<d0",1+H+2*b+s2,d0,"repeated partner count"),
        ("s²P^(2E/3)<d0",s2+2*E*P/3,d0,"displacement list length"),
        ("bP^(3E+xi)<H",b+(3*E+xi)*P,H,"sampled separator"),
        ("bP^(E+xi)<HU*",b+(E+xi)*P,H+U,"sampled cover"),
        ("q/(s² b U*)<1",q-s2-b-U,0,"impact single"),
        ("q N H BE²/(b s²)<1",q+1+H+2*BE-b-s2,0,"impact multiple"),
        ("NHb²<P^r",1+H+2*b,r*P,"repeated partner count"),
        ("two-time sampled mean",1+2*p+4*b+2*(s2-d0)+(4*E+4*xi)*P,p+H,"sampled list"),
    ]: test(name,x,y,match)
