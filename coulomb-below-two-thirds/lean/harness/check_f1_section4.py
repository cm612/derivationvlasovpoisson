"""Independent transcription of §4 scale conditions; exact exponents.
Print TSV, with matching frozen checks identified. Inner work only.
"""
from fractions import Fraction as F
from pathlib import Path
import runpy
script=runpy.run_path(str(Path(__file__).resolve().parents[2]/'Coulomb-739-check.py'))
eta=F(1,10**6)
p,H,W,h,d,ds,R=(eta*j for j in (100315,-173979,-80276,-260880,-370559,-130440,-100194))
q=F(-1);D=-F(1,3);nu1=F(207,10000); dflat=d-F(8,1000)
w=W-28314*eta; hc=min(h,D-2*W/3); rplus=max(d,hc+W); mu=max(0,h-hc); pu=p+mu; hc2=D-2*w/3
bflat=q-3*dflat;B=q-3*d;dplus=-(1+h)/2;r0=D+p/3;a0=max(r0,q-2*d);a1=max(h,a0,h+B+max(h,ds));a0f=max(r0,q-2*dflat)
print("section\tlevel\tbeta\tcomparison\trelation\tgap e(rhs)-e(lhs)\tagrees script")
for beta in (F(7,10),F(739,1000)):
    eps=-beta;s2=beta-1;s=s2/2;M=q-2*eps;omega=max(0,(5*h+2*q-p-6*eps)/4);C=max((1+3*h)/2,p+omega+max(a0,h)); y=D+pu/3;w0=h+M
    res=script['level'](beta,False)
    def test(l,x,z,key=None,weak=False):
        gap=z-x
        assert gap>0 or weak and gap==0,(beta,l,gap)
        status="not identified"
        if key:
            rel,sgap=res[key]
            assert sgap==gap,(beta,l,gap,key,sgap)
            status="yes: "+key
        print("\t".join(map(str,(4,"inner",beta,l,"<=" if weak else "<",gap,status))))
    for l,x,z,key in [
        ("Nhd²",1+h+2*d,0,"contact forest"),("Nh_c r_+²",1+hc+2*rplus,0,None),
        ("h(h+d_s)<d",h+max(h,ds),d,None),("pq/d²",p+q-2*d,0,"instantaneous Bernstein"),
        ("h_c'<h",hc2,h,None),("h_c'<w",hc2,w,None),("Nh_c'd²",1+hc2+2*d,0,None),
        ("(W/w)^3<H/h_c'",3*(W-w),H-hc2,None),("k sqrt(qW/H)<w²",p+(q+W-H)/2,2*w,None),
        ("d<dplus",d,dplus,"physical radius below near radius"),("dplus<D",dplus,D,"near radius below spacing"),
        ("D<h",D,h,"spacing below step"),("dplus<r0",dplus,r0,"near radius vs force split"),
        ("C+<pN^.0098",C,p+F(98,10000),None),("core within d",eps,d,"core inside contact scale"),
        ("self violation count",h,p,"self price violations"),("mixed violation count",1+4*h,p,"crossing price violations"),
        ("signed strengthened self",h+4*nu1,p,None),("signed strengthened mixed",1+4*h+4*nu1,p,None),
        ("flat mixed N h³dflat<ph",1+3*h+dflat,p+h,"signed positive mixed"),
        ("h²a1/eps<1",2*h+a1-eps,0,None),
        ("h²a1/eps<N^-nu1",2*h+a1-eps,-nu1,None),
        ("h(h+ds)/d<N^-nu1",h+max(h,ds)-d,-nu1,None),
        ("exclude slow core",h-p,2*q+3*h-5*eps,"exclude slow core visits"),
        ("exterior absorption",4*h+2*B,0,"exterior comparison, absorption"),
        ("hp_+²(q/d²+h)²",h+2*pu+2*max(q-2*d,h),0,None),
        ("mu_+(h+ds)<1",mu+max(h,ds),0,None),
        ("weighted row incidence",p+2*B,1,"weighted row incidence"),
        ("near T refined",4*h+B-eps,(1+5*h)/2,None),
        ("projected spatial shift",2*h+R+(1+h)/2,p+h,"score increments, spatial"),
        ("score square row",p+2*q-4*d,-d,"score squared row"),
        ("score sqrt(h/d)",(h-d)/2,p,"score revised"),
        ("score enlarged radius", (1+h)/2+y,p,"score increments, enlarged radius"),
        ("score error factor",max(h,ds)+C,p,None),
        ("Taylor remainder",C-nu1*(1-eta)/2,p,None),
        ("flat scale",eps,dflat,"signed flat scale"),
        ("flat abs",p+q-2*dflat,0,"signed flat abs"),
        ("flat row sq",3*p+2*q,3*dflat,"signed flat rows"),
        ("flat retarded",3*p+2*q+h,4*dflat,"signed flat retarded"),
        ("flat force aggregate",3*h+bflat-eps,p,"signed force aggregate"),
        ("flat omission term",omega+max(h,q-2*d),0,None),
        ("far repeated incidence",2*h+q-2*d+B,0,"signed repeated"),
        ("distinct incidence",h+B+(h-p)/2,0,"signed distinct"),
        ("flat far matrix",3*h+(1+h)/2+bflat,p,"signed far matrix"),
        ("flat omitted far",2*h+B+max(h,q-2*d),0,None),
        ("missing mean share",q+w0,0,"signed missing"),
        ("centered variance",w0+h,p,"signed gram"),
        ("centered max",(max(w0,2*h)+a0f),0,None),
        ("replace by G",pu+max(w0,2*h)+a0f,p,None),
        ("mean shift N h² dflat²",1+2*h+2*dflat,p,None),
        ("mean projection",2*h+(1+p)/2,p,"signed mean projection"),
        ("mean GLZ square",3*h/2,p/2,"signed mean square"),
        ("mean GLZ operator",2*h,0,None),
        ("mean GLZ row",p/2+q/2+3*h/2,0,None),
        ("mean GLZ sup",p+q+2*h-2*dflat,0,"signed mean sup"),
    ]: test(l,x,z,key,weak=l=="Nh_c r_+²")
    test("mixed expectation N³ h³q²d <= h sqrt(Nh³)",3+3*h+2*q+d,(1+5*h)/2,"mixed price",weak=True)
    # Demonstrate the false extension of the inner guard to outer, not a paper claim at outer.
    ho,do=-219583*eta,-390269*eta
    ao=max(ho,r0,q-2*do,ho+q-3*do+max(ho,ds))
    bad=-(2*ho+ao-eps)
    assert bad<0
    print("\t".join(map(str,(4,"outer (unsupported inner guard)",beta,"h²a1/eps<1","FAIL",bad,"paper uses separate §7 bootstrap"))))
