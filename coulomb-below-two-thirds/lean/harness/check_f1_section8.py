"""Independent rational transcription: macro scales, four partner rows, rescue, closure."""
from fractions import Fraction as F
from pathlib import Path
import runpy
source=runpy.run_path(str(Path(__file__).resolve().parents[2]/'Coulomb-739-check.py'))
u=F(1,10**6)
t,d,e,f,r,vs,vd,ve,astar,b,S,p,w,H,b0 = (u*i for i in (160558,163409,210398,128662,86398,91806,64764,33438,183351,394450,261000,100315,80276,173979,391223))
n=1-3*t;m=S-d;hatd=max(d,H);hatm=S-hatd;me=S-e;rho=n-2*d-4*vs;mid=(d+f)/2;dg=d+19882*u;vg=74185*u;mg=S-dg
Lam=n-2*d+p-2*e-m+3*(e-d)
cg=max(n-2*dg-mg,n-2*w-F(11,3)*mg,n-3*w-3*mg)
chi=min(2*(dg-d),2*f+4*vs-n,2*f+4*vg-n)
print("section\tlevel\tbeta\tcomparison\trelation\tgap e(rhs)-e(lhs)\tagrees script")
for beta in [F(7,10),F(739,1000)]:
 s2=beta-1;s=s2/2;eps=-beta
 result=source['level'](beta,False)
 def test(name,lhs,rhs,key=None,eq=False):
    gap=rhs-lhs
    assert (gap==0 if eq else gap>0),(beta,name,gap)
    status="not identified"
    if key and key in result:
        status=("yes: " if result[key][1]==gap else "different margin: ")+key
    print("\t".join(map(str,(8,"macro",beta,name,"=" if eq else "<",gap,status))))
 for name,x,y,key in [
 ("T small",t,S-p,"macro t"),("W² large",2*w,S-p,"macro w"),
 ("T>D",t,d,"macro d"),("T>H",t,H,"ad mac3"),("Wr>T",r,t,"macro minimum t"),
 ("W>Wr",w,r,"macro r>w"),("hatd<e",hatd,e,"macro drift index"),
 ("e-d<f",e,d+f,"macro regular witness mesh"),("hatm>r",r,hatm,"macro new late"),
 ("r<vs",r,vs,"macro r<vs"),("vs<m",vs,m,"macro last"),("m<f",m,f,"macro late vs secondary"),
 ("m<p",m,p,"macro late vs confidence"),("f<d",f,d,"macro f<d"),("2f<S",2*f,S,"macro s"),
 ("n<6r",n,6*r,"macro r local"),("t+r<1/3",t+r,F(1,3),"macro occupancy phase"),
 ("co-moving variation",max(n-3*d,p,0)+F(2,100),S/2,None),("small phase count",max(n-3*d,0),F(6,100),None),
 ("cold speed",F(2,100),r,"macro co-moving speed"),("eps/s small",eps-s,-F(1,3),"macro occupancy scale"),
 ("b<b0",b0,b,"macro radius"),("b<T D_J",t+e,b,"macro small radius"),
 ("bias",e,t+b,"macro bias"),("variance",e,t+(1-p-b)/2,"macro force variance"),("cap",e,t+1-p-2*b,"macro force loss"),
 ("sT<H",s-t,-H,"macro short time"),("s²/Wr<H",s2+r,-H,"macro short pulse"),
 ("T²D<DJ",e,2*t+d,"macro long duration"),("secondary rare",n,2*f+4*vs,"macro second"),
 ("secondary spatial count",n+rho,3*f,"macro secondary occupancy"),("secondary mixed",n-d-f+rho,me,None),
 ("secondary full",n-2*f+rho,hatm,None),("mild speed",vs+(d-f)/2,t,"macro mild speed"),
 ("early",n,2*e+m,"macro early"),("refine high",n,2*w+F(11,3)*m,"macro high"),("refine low",n,3*w+3*m,"macro low"),
 ("m/3<S/2-w",m/3,S/2-w,"macro narrow slabs"),("slab core",eps-s,-t-m,"macro slab length"),
 ("rescue d",d,dg,"macro rescue gain"),("rescue max",dg,astar,"macro rescue choice"),
 ("rescue speed",vg,w,"macro rescue ref"),("rescue exponent",vg,mg,"macro rescue speed valid"),
 ("rescue graph",n,2*f+4*vg,"macro rescue graph"),("rescue count all",2*(n-2*d)-4*vg-chi,me,None),
 ("Lambda",Lam,0,"macro rescue base"),("Lambda + cdagger",Lam+cg,0,None),
 ("Lambda + broad moderate",Lam+hatd-d+2*(d-f),0,"macro rescue moderate"),
 ("Lambda + phase centre",Lam+n-6*vg,0,"macro rescue phase"),
 ("rescue neighbour",n-2*d-4*vg+cg,0,None),("two-mesh first",e,2*d,"macro rescue mesh"),
 ("two-list geometric branch",n+p,2*S+2*d,"macro high early"),
 ("strong witness",rho-2*(d-f)/2,0,None),
 ("macro above b",p-1+2*b,0,None),("macro centre exterior gain",w,t,None),
 ("macro signed scale 1",u+p/2-w+s,-t,"ad mac"),("macro signed scale 2",u+p+s2,-t,"ad mac2"),
 ("moderate minimum below H",H,hatd+u,None),("moderate minimum above DJ",hatd+u,e,None),
 ("D contribution below T",t,d,None),
 ("old group mixed work",s-d,-H,None),("old group s²",s2,-H,None),
 ("core count",1-2*beta,0,"cutoff encounters per label"),
 ("trajectory rc",eps,-F(31,50),"trajectory core below rc"),("trajectory rc small",-F(31,50),-F(1,2),"trajectory rc below occupancy"),
 ("trajectory cap count",2*p-1+2*F(31,50),F(2,3),"trajectory inner Bernstein"),
 ("trajectory small components",s+2-2*F(31,50),F(2,3),"trajectory small components"),
 ("trajectory exceptional selected",3*p+s+H,F(2,3),"trajectory fixed exceptional"),
 ("trajectory exceptional exterior",2*p,F(2,3),"trajectory exceptional exterior"),
 ("core velocity work",2*p-w+s+H,1-beta,"core, velocity work"),
 ("core spatial work",2*p+s2,1-beta,"core, spatial work"),("core omitted",p,1-beta,"core, grouped terms"),
 ("flux bounded",(p-1)/2,-F(1,3),"flux, bounded-density terms"),
 ("flux excess",2*p-1,-F(2,3),"flux, excess-density terms"),
 ("flux weak",2*p-1,-F(1,2),"flux, weak error below fluctuations"),
 ("large radius weighted",3*p,F(1,2),"larger radius, speed-weighted occupancy"),
 ("large radius bulk",2*p,1,"larger radius, bulk occupancy"),
 ("trajectory square",3*p-2+F(4,3),F(1,3),"instantaneous truncated squares at mean spacing"),
 ("mesh derivative",-10+1+2*beta,p,None),
 ]:test(name,x,y,key)
 test("visit work identity",2-2*beta+s2,1-beta,"core, sum over visits",eq=True)
 test("excess convolution identity",F(4,3)*(p-1)+F(2,3)*(p+F(1,2)),2*p-1,"flux, two excess factors",eq=True)
 for j,ej,v,vp,a,db in [(0,d,vd,vd+8000*u,d,d),(1,e,ve,me-100*u,astar,dg)]:
    mj=S-ej
    for name,lhs,rhs,key in [
      ("positive v",0,v,"step%d v0"%j),("v<w",v,w,"step%d w"%j),("v<  m_j",v,mj,"step%d gain"%j),
      ("late count",n-2*ej-m+p,3*v,"step%d late"%j),("regular multiple",2*n-2*ej-2*d-m,4*vp,"step%d multiple"%j),
      ("two-list refined",n-2*w-2*ej+p-mj-m+3*(ej-d),F(8,3)*(mj-v),"step%d two"%j),
      ("v<vprime",v,vp,"step%d regular increment"%j),("vprime<mj",vp,mj,"step%d regular gain"%j),
      ("vprime<vg",vp,vg,"step%d regular speed"%j),
    ]:test(f"j{j} "+name,lhs,rhs,key)
    # A,J,K change only when a=bar d (at endpoints or coincident); affine endpoints suffice for all convex maxima.
    for tag,M,a0,kappa,bar,xmax in [("row1",mj,a,0,db,vp),("row2",mg,dg,0,d,vg),("row3",hatm,d,0,d,r),("row4",hatm,f,rho,d,r)]:
      J=max(bar-a0,0);K=max(a0-bar,0);A=n-2*bar;C=b-t-bar
      for name,lhs,rhs in [
       ("speed",xmax,M),("secondary direct",n-2*min(a0,mid)+rho,M),("K",K,C),("A−M",A-M,2*C),
       ("A+2J",A+2*J,3*M),("A+3(J+K)",A+3*(J+K),4*M),("J+K",J+K,M),
       ("A−M min",A-M,min(a0,bar)),("J+(A−M)/3",J+(A-M)/3,min(a0,bar)),
       ("last",n-4*a0+p-2*M+2*max(J,A-M)+kappa,0),
      ]:test(f"j{j} {tag} "+name,lhs,rhs)
 for h,d0 in [(-260880*u,-370559*u),(-219583*u,-390269*u)]:
    mu=max(0,h-(-F(1,3)+2*w/3));mup=max(0,h-(-F(1,3)+2*(w+28314*u)/3))
    # larger primed contact multiplicity: W' = W N^-0.028314.
    for name,lhs,rhs in [
      ("annulus projections",mu-100194*u,0),("annulus rows",mu+p-1-2*d0,0),
      ("omission refined virial",mup+s2,h),("omission speed",mu+s,0),
      ("omitted visit count",2*p+mu-h,2-2*beta),("trajectory exceptional regular",3*p+s-h,F(2,3)),
      ("core step",h,s),("r small",-F(1,2),d0),
    ]:test(str(h)+" "+name,lhs,rhs)
