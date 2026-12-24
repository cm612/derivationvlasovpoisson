# Exact rational ledger for ISOLATED-PROOFS.md (task 12, auditor). Units: exponents of N, from the frozen table (j/10^6).
# Every comparison is "lhs << rhs"  iff  e(rhs) - e(lhs) > 0.  Exit 0 iff all rows pass.  Run: python3 check_isolated_proofs.py
from fractions import Fraction as F
import sys
def e(j): return F(j, 10**6)
ok = True
def lt(sec, tag, l, r):
    global ok
    g = r - l; ok &= g > 0
    print(f"  {'ok  ' if g > 0 else 'FAIL'} [{sec}] {tag:70s} gap={float(g):.7f}")
# frozen scales (table of Coulomb-739.tex L452-470)
p=e(100315); tau=e(-100194); h=e(-260880); d=e(-370559); H=e(-173979); W=e(-80276)
Wr=e(-86549); d0=e(-217305); b_s=e(-304358); h0=e(-217614); ds=e(-130440)
Ustar=e(-43635); rho=e(-565751); Rf=e(-501919); Yf=e(-315000); P=e(20069); h1=e(-219583)
d1=e(-390269); sigma=e(-658567); u0=e(-90253); Dp=e(-350052)
q=F(-1); N=F(1)
b_f=e(-90000)           # b = N^{-90/1000} of section "A centred predictor" (L5347), NOT the b of the scale table
betas=(F(7,10),F(739,1000))

def sec_F88():
    S="F88"
    m=8
    # E Z^0 : sum_ij J_ij ((rho/R)^m + R/b) << p tau, with sum J <= N tau rho + p J_*, J_* = q rho/R^2
    Jstar = q + rho - 2*Rf
    lt(S,"N rho (rho/R)^8 << p            [main part of sum J times (rho/R)^m]", N+rho+m*(rho-Rf), p)
    lt(S,"N rho R/b << p                   [main part of sum J times R/b]",       N+rho+(Rf-b_f), p)
    lt(S,"J_* (rho/R)^8 << tau             [pJ_* part, m=8]",                      Jstar+m*(rho-Rf), tau)
    lt(S,"J_* R/b << tau                   [pJ_* part]",                           Jstar+Rf-b_f, tau)
    # variance sum E|Z^0|^2 <~_L (q/rho) sum J = tau + p q^2/R^2
    lt(S,"p q^2/R^2 << tau                 [variance, J_* part]",                  p+2*q-2*Rf, tau)
    # Bernstein: sqrt(p*Var) << p tau  iff  p tau >> 1 ; cap term p q/eps << p tau
    lt(S,"1 << p tau                       [sqrt(p tau) << p tau]",                F(0), p+tau)
    for beta in betas:
        eps=-beta
        lt(S,f"q/eps << tau (beta={beta})                  [cap p q/eps << p tau]", q-eps, tau)
        lt(S,f"eps << rho (beta={beta})",                                            eps, rho)
    # product bound constants: row-sum delta = C (N^{-3 zeta}+tau^2) < 1/2 for N large: needs only tau<0
    lt(S,"tau^2 << 1 (Jacobian row-sum)",                                          2*tau, F(0))
    lt(S,"rho << R (shells z<=rho inside the 20R coarse ball)",                    rho, Rf)
    # number of dyadic shells between eps and rho is O(L): log2(rho/eps) = c log N, c>0 constant
    for beta in betas:
        print(f"  info [F88] number of shells between eps and rho: (beta-0.565751) log2 N = {float(beta+rho):.6f} log2 N  (O(L))")


def sec_F107():
    S="F107"
    Rr=Rf; hh=h1                      # outer step h=h_1
    lam=e(108759); Gam=e(108819)
    A0=(q+hh)/2; T0=Gam+A0; D0=tau+T0   # Delta_0 = tau T_0
    bulk=1+3*tau; Pp=1+4*tau+A0         # W_0 = N tau^3, P = N tau^4 A_0
    B=q-2*Rr; f=1+tau+2*Rr; g=q+tau-2*Rr; n=1+f
    print(f"  info [F107] A_0={float(A0):.7f} T_0={float(T0):.7f} Delta_0={float(D0):.7f} (ISOLATED.md printed -0.621815: a misprint, frozen row 'outer signed suff shift' gap 70831/2000000)")
    lt(S,"Delta_0 << rho  (frozen row 'suff shift' 70831/2e6)", D0, rho)
    lt(S,"Delta_0 << R", D0, Rr)
    lt(S,"R^3 << rho^2   (R-cost absorbed by (rho/R)^2)", 3*Rr, 2*rho)
    lt(S,"P (rho/R)^2 << p h        [sum of conditional means, 1st term]", Pp+2*(rho-Rr), p+hh)
    lt(S,"P g tau A_0/R << p h      [sum of conditional means, 2nd term]", Pp+g+tau+A0-Rr, p+hh)
    lt(S,"p << n tau^2 f            [incidence remainders, degree B]", p, n+2*tau+f)
    lt(S,"p << n tau^2 g            [incidence remainders, degree C]", p, n+2*tau+g)
    lt(S,"tau^2 << g                [two distinct indices in the square]", 2*tau, g)
    Jt=e(15295); hp=Jt+hh
    lt(S,"(h')^2 << (rho/R)^2       [marker error]", 2*hp, 2*(rho-Rr))
    fh=1+hh+2*Rr
    lt(S,"N tau Delta_0 f_h tau^2 << p h   [suff marker]", 1+tau+D0+fh+2*tau, p+hh)
    lt(S,"N tau Delta_0 R tau << p h       [suff time]",   1+tau+D0+Rr+tau, p+hh)
    lt(S,"B Delta_0 << h                   [marker gain]", B+D0, hh)
    lt(S,"T_0 << 1", T0, F(0))
    # row sum of D(Z+theta Q): Delta_0 B_0/R <= N^{-2 zeta} Delta_0/R << 1
    lt(S,"Delta_0/R << 1 (near-identity row sum of Z+theta Q)", D0-Rr, F(0))
    # order of derivatives actually used in the signed estimate: second derivatives of the tensor, flow derivatives to order 3

def sec_F71():
    S="F71"
    xi=F(1,10**8)
    ts=-xi+p+2*rho-4*tau; ath=ts-h
    print(f"  info [F71] t_*={float(ts):.7f}  a_th={float(ath):.7f}")
    lt(S,"1 << N h a_th^2   (Bernstein: N y B^2 at y=h, B=a_th)", F(0), 1+h+2*ath)
    lt(S,"1 << N h^2 a_th   (Bernstein: N y^2 B at y=h, B=a_th)", F(0), 1+2*h+ath)
    lt(S,"q/h << t_*        (far impulse + mean-field subtraction)", q-h, ts)
    lt(S,"q h/t_*^2 << 1    (clipping: O(qh/t_*) << t_*, near-row variance)", q+h-2*ts, F(0))
    lt(S,"p q h^2 << t_*    (centring error of n=p prescribed receivers)", p+q+2*h, ts)
    for beta in betas:
        eps=-beta
        lt(S,f"h eps^2 << t_* (beta={beta})  [mean bias]", h+2*eps, ts)
    lt(S,"h q << t_*        [mean bias, self term]", h+q, ts)
    lt(S,"eps^2 << q  (N eps^2 <= 1)", -2*betas[0], q)
    # Bernstein exponent for y>=h, B>=a_th is monotone increasing in y and B: min over y in [h,1], B in [a_th,inf) is at the corner
    lt(S,"corner: min(N y B^2, N y^2 B) at (h,a_th) >> 1 (both rows above)", F(0), min(1+h+2*ath, 1+2*h+ath))
    # cover count -> volume : n y^3 with n=p/(N y B^2)+p/(N y^2 B)  =>  p q (y^2/B^2 + y/B)  (identity, checked symbolically below)
    for yv in (F(0), h):
        for Bv in (ath, F(0)):
            n1=p+q-yv-2*Bv; n2=p+q-2*yv-Bv
            print(f"  info [F71] y={float(yv):.4f} B={float(Bv):.4f}: count exps {float(n1):.4f}, {float(n2):.4f}; volume exps {float(n1+3*yv):.4f} = p q y^2/B^2, {float(n2+3*yv):.4f} = p q y/B")

def _solve3(A,bv):
    # exact Cramer for 3x3 over Fractions; returns None if singular
    def det(M): return (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0]))
    D=det(A)
    if D==0: return None
    out=[]
    for k in range(3):
        M=[row[:] for row in A]
        for i in range(3): M[i][k]=bv[i]
        out.append(det(M)/D)
    return out
def sec_F44():
    S="F44"
    from itertools import combinations
    global ok
    Pe=e(20069); c=F(10722,10000); E=F(21473,10000); a=F(21413,10000); xi=F(30,10000)
    bb=e(-391223)                       # b of the scale table
    lt(S,"b P^{3E} << H", bb+3*E*Pe, H)
    lt(S,"2c < E_*", 2*c, E); lt(S,"a_* < 2c", a, 2*c); lt(S,"xi < E_*/3", xi, E/3)
    for beta in betas:
        s2=-(1-beta)-(F(0))             # s^2 = q/eps = N^{-1+beta}
        r=(d0-s2)/Pe
        print(f"  info [F44] beta={beta}: s^2=N^{float(s2):.4f}, P^r=d_0/s^2 with r={float(r):.7f}")
        lt(S,f"N H b^2 s^2 << d0      (beta={beta})", 1+H+2*bb+s2, d0)
        lt(S,f"s^2/U_* << d0           (beta={beta})", s2-Ustar, d0)
        lt(S,f"E_* < r                  (beta={beta})", E, r)
        lt(S,f"final mean N k^2 b^4/H (s^2/d0)^2 P^(4E+4xi) << p (beta={beta})", 1+2*p+4*bb-H+2*(s2-d0)+(4*E+4*xi)*Pe, p)
        lt(S,f"case f+g-v<xi: 2F<=6xi < 2r (beta={beta})", 6*xi, 2*r)
        lt(S,f"CRUDE pc:list count (all pairs at separation D''): final mean * P^(2E_*) << p (beta={beta})", 1+2*p+4*bb-H+2*(s2-d0)+(4*E+4*xi)*Pe+2*E*Pe, p)
    # EXACT case f+g-v>=xi: Phi=(2c-f)_+ - g + max(v,f-g-xi) is convex piecewise linear; maximise over the polytope
    #   0<=f<=E, 0<=g<=E, 0<=v, 2f-g-3v>=0, f+g-v>=xi   (rows: row.x >= rhs); max at a vertex.
    cons=[([1,0,0],F(0)),([-1,0,0],-E),([0,1,0],F(0)),([0,-1,0],-E),([0,0,1],F(0)),([2,-1,-3],F(0)),([1,1,-1],xi)]
    verts=[]
    for T in combinations(range(len(cons)),3):
        A=[[F(x) for x in cons[i][0]] for i in T]; bv=[cons[i][1] for i in T]
        x=_solve3(A,bv)
        if x is None: continue
        if all(sum(F(cons[j][0][k])*x[k] for k in range(3))>=cons[j][1] for j in range(len(cons))) and x not in verts:
            verts.append(x)
    best=max(((max(2*c-f,F(0))-g+max(v,f-g-xi)),(f,g,v)) for (f,g,v) in verts)
    print(f"  info [F44] polytope has {len(verts)} vertices; exact max of Phi = {float(best[0]):.7f} at (f,g,v)={tuple(float(t) for t in best[1])}; E_*-xi={float(E-xi):.7f}")
    good = best[0]<=E-xi
    ok &= good
    print(f"  {'ok  ' if good else 'FAIL'} [F44] exact vertex max of Phi <= E_*-xi (equality at the vertex (E_*,0,0))")

def sec_F119():
    S="F119"
    nu=6*F(1,10**6)                       # nu = 6 eta, eta=1e-6
    # s^2 n(V)/V^2 <= s_up^2 n(V)/V^2 <= N^{nu}/sqrt(p) * (k=p) for W_r<=V<=R_1 ; want <= N^{-nu}:  need  sqrt(p) >> N^{2 nu}
    lt(S,"s^2 n(V)/V^2 <= N^{nu}p^{-1/2} <= N^{-nu}   i.e.  N^{2 nu} << sqrt(p)  (k=p)", 2*nu, p/2)
    print(f"  info [F119] exponent of s^2 n(W_r)/W_r^2 is at most nu - p/2 = {float(nu-p/2):.7f} (frozen rows s^2 n(V)/V^2<=N^-nu, gap ~ .05)")
    # spot-check (not part of the exit status): DG eigenvalues in [1/(1+t), 2(1+log(1+t))/(1+t)] (units 1/eps), t=r/eps
    import math
    worst_lo=1e9; worst_hi=1e9
    for k in range(-60,200):
        t=10**(k/10.0)
        tang=math.log1p(t)/t; rad=1/(1+t); hi=2*(1+math.log1p(t))/(1+t); lo=1/(1+t)
        worst_lo=min(worst_lo, min(tang,rad)/lo-1); worst_hi=min(worst_hi, hi/max(tang,rad)-1)
    print(f"  info [F119] float spot check of DG eigenvalue sandwich: min relative lower slack={worst_lo:.3e} (>=0; equality at the radial eigenvalue), min relative upper slack={worst_hi:.3e} (>0)")
    global ok
    ok &= worst_lo>=-1e-12 and worst_hi>0

def sec_F116():
    S_="F116"
    e6=F(1,10**6)
    t,d,e,f,r,vs=(e6*x for x in (160558,163409,210398,128662,86398,91806))
    Sx=e6*261000; pi=e6*100315; w=e6*80276; hh=e6*173979   # s^2<=N^-Sx ; W=N^-w ; H=N^-hh
    n=1-3*t; M=n-3*d; Rr=-(t+d); m=Sx-d
    V0=F(-2,100)
    lt(S_,"n-3d>0 (M>=1, so (n-3d)_+=n-3d)",0,M)
    lt(S_,"R=TD>=D_sp: -(t+d) > -1/3",F(-1,3),Rr)
    lt(S_,"(M+k)s << V0  [max(M,pi) - S/2 < -.02]",max(M,pi)-Sx/2,V0)
    lt(S_,"M V0^3 << 1  (frozen 'small phase count' 31901e-6)",M+3*V0,0)
    lt(S_,"W_r << V0",-r,V0)
    lt(S_,"R << T W_r  (d>r)",Rr,-t-r)
    lt(S_,"s << W_r",-Sx/2,-r)
    lt(S_,"M s << V0",M-Sx/2,V0)
    lt(S_,"T D_s << T W_r  (f>r)",-t-f,-t-r)
    lt(S_,"T << W_r",-t,-r)
    lt(S_,"D << T  (d>t)",-d,-t)
    lt(S_,"k lambda << 1: pi+2w-S<0  (s^2<=N^-S, lambda=s^2/W^2)",pi+2*w-Sx,0)
    lt(S_,"s^2/W_r << H",-Sx+r,-hh)
    lt(S_,"s T << H",-Sx/2-t,-hh)
    lt(S_,"D_min << H and T D_min/H << T (D_min=N^-(dhat+delta))",-max(d,hh)-F(1,10**7),-hh)
    dh=max(d,hh)
    Lam=n-2*d+pi-2*e-m+3*(e-d)
    lt(S_,"Lambda<0",Lam,0)
    lt(S_,"Lambda+dhat-d+2(d-f)<0",Lam+dh-d+2*(d-f),0)
    for ej,vj in ((d,e6*64764),(e,e6*33438)):
        lt(S_,f"n-2e_j-m+pi<3v_j at e_j={float(ej):.6f}",n-2*ej-m+pi,3*vj)
    for beta in (F(7,10),F(739,1000)):
        eps=-beta; sx=(-1+beta)/2          # s^2=q/eps  => s=N^((beta-1)/2)
        lt(S_,f"M eps/R << 1 (beta={float(beta)})",M+eps-Rr,0)
        lt(S_,f"N eps^2 << 1 (beta={float(beta)})",1+2*eps,0)
        lt(S_,f"eps/s << R (displacements) (beta={float(beta)})",eps-sx,Rr)
        lt(S_,f"eps/s << T N^-m (beta={float(beta)})",eps-sx,-t-m)
        assert sx<=-Sx/2, "s^2=q/eps must be <= N^-S"
    # tent conversion: theta=eps/W, ell=lambda: physical half-width h = ht*theta <= L^-4 eps/s  iff  ell ht^2 <= L^-8
    lt(S_,"refine:cap error: lambda*W*(1/W_r+M/V0)*J' << 1 with J' << W/s  (s/W_r + M s/V0 << 1): s/W_r",-Sx/2+r,0)
    lt(S_,"refine:cap error: M s/V0",M-Sx/2-V0,0)

def sec_F23():
    S_="F23"
    global ok
    e6=F(1,10**6)
    nu=6*e6; pi=e6*100315; w=e6*80276; rb=e6*86549; h=e6*173979   # block level: W=N^-w, W_r=N^-rb, H=N^-h (L452-470)
    sig=-nu-w-pi/2                                       # s_up = N^{-nu} W / sqrt(p)
    eR0=nu+pi+2*sig+rb                                    # R_0 = N^nu k s_up^2 / W_r  (k=p)
    eR1=nu-w; eRf=eR1-nu/4                                # R_1=N^nu W, R_flat=N^{-nu/4}R_1
    t1=sig+2*eR0+rb+w-eR1                                 # s_up R_0^2/(W_r W R_1)
    ok1=(t1==-4*nu+3*(rb-w)-pi/2)
    print(f"  info [F23] ad:iter term1 exponent = {float(t1):.7f} = -4nu+3(r-w)-pi/2 : identity {'ok' if ok1 else 'FAILED'}"); ok&=ok1
    lt(S_,"ad:iter term1 <= N^{-4nu}(W/W_r)^3/sqrt p << 1",t1,0)
    lt(S_,"(W/W_r)^3 << sqrt(p)  [ad:parameters]",3*(rb-w),pi/2)
    t2=pi+2*sig+rb-eR0+2*(eR1-eRf)                         # (k s_up^2/(W_r R_0)) R_1^2/R_flat^2
    ok2=(t2==-nu/2); print(f"  info [F23] ad:iter term2 exponent = {float(t2):.7f} = -nu/2 : {'ok' if ok2 else 'FAILED'}"); ok&=ok2
    lt(S_,"ad:iter term2 <= N^{-nu/2}",t2,0)
    lt(S_,"s n(V)/V <= N^{-nu} at V=W_r (s<=s_up): 2nu-(r-w) < -nu",2*nu-(rb-w),-nu)
    lt(S_,"s^2 n(V)/V^2 <= N^{-nu} at V=W_r: nu-pi/2 < -nu",nu-pi/2,-nu)
    lt(S_,"V>=R_1, V<=2R_max: s^2 n(V)/V^2 <= 2 N^{-nu}/sqrt p  <=  N^{-nu}",-nu-pi/2,-nu)
    lt(S_,"k q/(H W_r^3) <= N^{-nu}  [ad:parameters; used for force term in D(R)]",pi-1+h+3*rb,-nu)

def sec_F102():
    S_="F102"
    e6=F(1,10**6)
    p=e6*100315; tau=e6*(-100194); W=e6*(-80276); rho=e6*(-565751); R=e6*(-501919); q=F(-1)
    for level,h,d in (("inner",e6*(-260880),e6*(-370559)),("outer",e6*(-219583),e6*(-390269))):
        for beta in (F(739,1000),F(7,10)):
            eps=-beta; M=q-2*eps
            fe=1+tau+2*eps                                 # f_eps = N tau eps^2
            for mname,mu in (("narrow",F(0)),("wide",F(1,3)+h+F(2,3)*W)):
                tag=f"[{level},b={float(beta)},{mname}]"
                lt(S_,tag+" mu(Mq tau sqrt(N tau f_eps))<<h",mu+M+q+tau+(1+tau+fe)/2,h)
                lt(S_,tag+" mu(Mq)<<h",mu+M+q,h)
                lt(S_,tag+" mu tau^3<<h",mu+3*tau,h)
                lt(S_,tag+" mu F_z(q/z^2) tau q/h <<h  (F_z=1,z=eps)",mu+M+tau+q-h,h)
                lt(S_,tag+" mu F_z(q/z^2) tau q/h <<h  (F_z=N h^3 f_z: N h^3 tau)",mu+1+3*h+tau+tau+q-h,h)
                lt(S_,tag+" (q/z^2) tau h^2 p_+ F_z q/h^3 << p h  (F_z=1)",M+tau+2*h+p+mu+0+q-3*h,p+h)
    # boundary estimate: v^3 w^3 * min(1,z^2/v^2) <= z^2 v w^3 : exact algebra, checked on a grid of exponents
    import itertools
    okb=True
    for a,b in itertools.product(range(-12,1),range(-12,1)):   # v=N^{a/4}, z=N^{b/4}
        v=F(a,4); z=F(b,4); lhs=3*v+(min(F(0),2*z-2*v))
        okb&= lhs<=2*z+v
    print(f"  {'ok  ' if okb else 'FAIL'} [F102] boundary estimate algebra: v^3 min(1,z^2/v^2) <= z^2 v (grid)")
    global ok
    ok&=okb

def sec_M10():
    S_="M10"
    e6=F(1,10**6)
    t,d,e,f,r,vs=(e6*x for x in (160558,163409,210398,128662,86398,91806))
    Sx=e6*261000; pi=e6*100315; w=e6*80276; hh=e6*173979
    n=1-3*t; m=Sx-d; mJ=Sx-e
    dh=max(d,hh)
    dd=d+e6*19882; md=Sx-dd; vd=e6*74185
    rho=n-2*d-4*vs
    Lam=n-2*d+pi-2*e-m+3*(e-d)
    cd=max(n-2*dd-md, n-2*w-F(11,3)*md, n-3*w-3*md)
    chi=min(2*(dd-d), 2*f+4*vs-n, 2*f+4*vd-n) if False else min(2*(dd-d), 2*f+4*vs-n, 2*f+4*vd-n)
    lt(S_,"Lambda<0",Lam,0)
    lt(S_,"R' N^Lambda<<1 for R'<=N^{dhat+delta-d}: Lambda+dhat-d  (delta<gap)",Lam+dh-d,0)
    lt(S_,"R' N^{Lambda+2(d-f)}<<1: Lambda+dhat-d+2(d-f)  (delta<gap)",Lam+dh-d+2*(d-f),0)
    lt(S_,"Lambda+c_dagger<0",Lam+cd,0)
    lt(S_,"n-2d-4v_dagger+c_dagger<0",n-2*d-4*vd+cd,0)
    lt(S_,"Lambda+n-6v_dagger<0 (deferred contacts, P' N^{Lambda+n-6v_dagger}<<P')",Lam+n-6*vd,0)
    lt(S_,"n-2f-4v_dagger<0",n-2*f-4*vd,0)
    lt(S_,"n-2f-4v_s<0",n-2*f-4*vs,0)
    lt(S_,"n-3f+rho<0",n-3*f+rho,0)
    lt(S_,"2(n-2d)-4v_dagger-chi_dagger<m_J",2*(n-2*d)-4*vd-chi,mJ)
    lt(S_,"n<2e+m  (one-list bound before t_J)",n,2*e+m)
    lt(S_,"n+pi-2S-2d<0  (branch A_1=e_j, fast case)",n+pi-2*Sx-2*d,0)
    for ej,vj in ((d,e6*64764),(e,e6*33438)):
        lt(S_,f"n-2e_j-m+pi-3v_j<0 at e_j={float(ej):.6f} (second test, any R')",n-2*ej-m+pi,3*vj)
    # tail vs catalogue (T2): b=ceil(C P'), mean<=P' N^{-c0}: exponent c0 = min of the gaps above; need C c0 log N >= C'' log N : fixed C large
    c0=min(-(Lam+cd),-(Lam+n-6*vd),n-2*ej-m+pi if False else (3*e6*33438-(n-2*e-m+pi)))
    lt(S_,"c0>0 for the T2 tail (min gap of the mean-bound rows)",0,c0)
    print(f"  info [M10] c_dagger={float(cd):.6f}, chi_dagger={float(chi):.6f}, rho={float(rho):.6f}, c0={float(c0):.7f}")

def sec_F106b():
    S_="F106b"
    # outer level: h=h1, d=d1;  lambda=N^{108759 eta}, Gamma=N^{108819 eta} (eta=1e-6), A0=sqrt(qh), d_+=(Nh)^(-1/2), r=d_+/lambda
    lam=e(108759); Gam=e(108819)
    h=h1; A0=(q+h)/2; dpl=-(1+h)/2; r=dpl-lam; T0=Gam+A0
    assert A0==h+dpl            # A_0 = h d_+ exactly, so A_0/lambda = h r
    gam0=F(-1,100); Z0=q+h-r-gam0
    assert q+h-r-Z0==gam0       # Z_0 = q h/(r gamma_0)
    Bs=q-3*d1; r0=F(-1,3)+p/3   # B_*=q/d^3; r0 = D + p/3 as in the F102 ledger
    a1s=(("h",h),("q/d^2",q-2*d1),("r0",r0),("matrix",q-2*d1),("h^2B*",2*h+Bs))
    crit=1+4*tau+h+r            # N tau^4 h r = P/lambda
    lt(S_,"critical: P/lambda = N tau^4 h r << p h  (tail rows (a) and distinct near edges to radius r)",crit,p+h)
    lt(S_,"P/lambda: N tau^4 A0/lambda << p h (same number)",1+4*tau+A0-lam,p+h)
    lt(S_,"hat/offset term: N tau^4 h R << p h",1+4*tau+h+Rf,p+h)
    lt(S_,"R<<r (cut-off exceeds the offsets)",Rf,r)
    lt(S_,"r<<d_+ (lambda>>1: cut-off inside the annulus d_+/4)",r,dpl)
    lt(S_,"near cap: p sqrt(h/p) << N h r",(p+h)/2,1+h+r)
    lt(S_,"near edge at i or k with extra h^2 B<=gamma_0: N tau^4 gamma_0 h r << p h",1+4*tau+gam0+h+r,p+h)
    lt(S_,"edge at j only: N tau^4 gamma_0 h r << p h (heavy entry <= gamma_0/h^2)",1+4*tau+gam0+h+r,p+h)
    for beta in betas:
        eps=-beta; M=q-2*eps
        lt(S_,f"eps<<r (beta={beta}) (secant comparison at comparable denominators)",eps,r)
        lt(S_,f"light dense: tau h^(5/2) tau^(5/2)/eps << p h (beta={beta})",tau+F(5,2)*h+F(5,2)*tau-eps,p+h)
        lt(S_,f"five-label incidence: tau h^2 p M sqrt(h/p) << p h (beta={beta})",tau+2*h+p+M+(h-p)/2,p+h)
    lt(S_,"five-label mean: tau h^2 N tau^3 h r << p h",tau+2*h+1+3*tau+h+r,p+h)
    for nm,a1 in a1s:
        lt(S_,f"sparse light / heavy fixed part: N tau^4 h^3 a_1 << p h  [a_1={nm}]",1+4*tau+3*h+a1,p+h)
        lt(S_,f"sufficient form h^3 a_1 << A0/lambda = h r  [a_1={nm}]",3*h+a1,h+r)
        lt(S_,f"repeated l above h: tau^4 a_1 << p h  [a_1={nm}]",4*tau+a1,p+h)
        lt(S_,f"repeated l below h: tau^3 h^2 a_1 / r << p h  [a_1={nm}]",3*tau+2*h+a1-r,p+h)
    lt(S_,"gamma-part, fixed: N tau^4 h^3 (gamma_0 r/h^2) = N tau^4 gamma_0 h r << p h",1+4*tau+3*h+(gam0+r-2*h),p+h)
    lt(S_,"gamma-part, repeated l above h: tau^4 gamma_0 r/h^2 << p h",4*tau+gam0+r-2*h,p+h)
    lt(S_,"gamma-part, repeated l below h: tau^3 gamma_0 << p h",3*tau+gam0,p+h)
    lt(S_,"gamma_0<<1",gam0,F(0))
    lt(S_,"h^3 (gamma_0 r/h^2) << A0/lambda = h r",3*h+(gam0+r-2*h),h+r)
    lt(S_,"heavy entries: sum_{ml} B 1_{B>1} <~ N + p q/r^3 : p q/r^3 << N",p+q-3*r,F(1))
    lt(S_,"exclusion tube: N^2 h Z0^2 (Z0/r)^2 << p",2+h+2*Z0+2*(Z0-r),p)
    lt(S_,"Z0/r<<1",Z0-r,F(0))
    # excluded visits have y u<~Z0 and u>=y>=r... ; on S_0: h^2 B <= q h/(y^2 u) <= q h/(Z0 r)=gamma_0 (identity above)
    print(f"  info [F106b] h^2 q/r^3 exponent = {float(2*h+q-3*r):.6f} (> 0: the bound h^2 B_*<<1 of new:prop is NOT available with cut-off r; h^2 B<=gamma_0 only through the exclusion)")
    assert 2*h+q-3*r>0
    # a_1 of the outer F102 level are those of check_f102.py

def sec_F97_F104():
    S_="F97/F104"
    D_=F(-1,3); zeta=F(2,10**8); b_=F(-9,100)            # b = N^{-90/1000} fine-predictor speed cutoff (L5347)
    Jt_out=e(15295); u0=e(-90253); um=u0+e(27000)       # u_m = u_0 N^{27000/10^6}
    mu_w=F(1,3)+h1+F(2,3)*W
    for level in ("inner","outer"):
        hh = h if level=="inner" else h1
        dd = d if level=="inner" else d1
        Jt = F(0) if level=="inner" else Jt_out
        hp = hh+Jt; ell = h1 if level=="inner" else tau
        dpl = -(1+hh)/2
        A = 1+tau+rho; f=1+tau+2*Rf; fp=1+hp+2*Rf; g=q+tau-2*Rf; fh=1+hh+2*Rf; frho=1+tau+2*rho
        Bs=q-3*dd
        for beta in betas:
            eps=-beta
            # ---- F97: marker (new:movingpowers) and the variance / Bernstein rows
            lt(S_,f"[{level}] A f' h'^2 << ph (mean: J_* N f f' h'^2 = A f' h'^2, J_*=q rho/R^2)",A+fp+2*hp,p+hh)
            lt(S_,f"[{level}] A f' N^(16 zeta)(rho/R)^8 << ph (Taylor remainder order 8)",A+fp+16*zeta+8*(rho-Rf),p+hh)
            lt(S_,f"[{level}] A f' R/b << ph (score/cut-off variation)",A+fp+Rf-b_,p+hh)
            lt(S_,f"[{level}] A f' tau^2 f f' R/rho << ph (six-label sum new:other times J_* R/rho)",A+fp+2*tau+f+fp+Rf-rho,p+hh)
            lt(S_,f"[{level}] A f' g^4 << ph (marked visit near a third source, L7215-7222; uses f_h<=f')",A+fp+4*g,p+hh)
            lt(S_,f"[{level}] q/R << h (incidence term p J_*, J_*(R/rho)=q/R)",q-Rf,hh)
            lt(S_,f"[{level}] R << h b (extension of the interval costs R/b)",Rf,hh+b_)
            lt(S_,f"[{level}] h' << tau and h' << rho/R",hp,min(tau,rho-Rf))
            # variance: V = alpha^2 a' f' + p q^2/R^2  (alpha=1/J_t on the suffix)
            lt(S_,f"[{level}] variance suffix: l f'/J_t^2 << p h^2",ell+fp-2*Jt,p+2*hh)
            lt(S_,f"[{level}] variance current interval: h f' << p h^2",hh+fp,p+2*hh)
            lt(S_,f"[{level}] variance initial endpoint: tau f' << p tau^2",tau+fp,p+2*tau)
            lt(S_,f"[{level}] variance incidence: p q^2/R^2 << p h^2",p+2*q-2*Rf,p+2*hh)
            lt(S_,f"[{level}] Bernstein cap: s_*^2 << h (beta={beta})",q-eps,hh)
            # ---- F104
            for nm,mu in (("narrow",F(0)),("wide",mu_w)):
                lt(S_,f"[{level}] 104a mu_+ N h'^3 f_rho (q/rho) h'/tau << h [{nm}]",mu+1+3*hp+frho+q-rho+hp-tau,hh)
            lt(S_,f"[{level}] 104e A f' h'^3/tau << ph (last term of the identity)",A+fp+3*hp-tau,p+hh)
            lt(S_,f"[{level}] 104f A f' q/R << ph (edge e=ik)",A+fp+q-Rf,p+hh)
            lt(S_,f"[{level}] 104g N rho h' q/R << ph (edge e=ij, boundary estimate)",1+rho+hp+q-Rf,p+hh)
            lt(S_,f"[{level}] 104h A f'(g h'/tau)(R/d_+ + h'/tau) << ph (edge e=jk)",A+fp+g+hp-tau+max(Rf-dpl,hp-tau),p+hh)
            lt(S_,f"[{level}] 104i A f' (h'/R)(q/d_+) << ph (edge to a fourth mark; q/d_+=h d_+)",A+fp+hp-Rf+(q-dpl),p+hh)
            lt(S_,f"[{level}] 104j direct ij term: sum is h u^2 <~_L h << ph (algebra N^2q^2=1)",hh,p+hh)
            lt(S_,f"[{level}] rho << h b (t-b_1 <~ h + y/u since z<=rho)",rho,hh+b_)
            if level=="inner":
                for nm,a1 in (("h",hh),("q/d^2",q-2*dd),("r0",D_+p/3),("matrix",hh+Bs+ds),("h^2B*",2*hh+Bs)):
                    lt(S_,f"[inner] 104c A f' h' h a_mark/R << ph [a_mark=a_1={nm}]",A+fp+hp+hh+a1-Rf,p+hh)
            else:
                # a_mark = D + p_+ q/h^2 + q/(h d u_m)
                for nm,mu in (("narrow",F(0)),("wide",mu_w)):
                    for tm,am in (("D",D_),("p_+ q/h^2",p+mu+q-2*hh),("q/(h d u_m)",q-hh-dd-um)):
                        lt(S_,f"[outer] 104c A f' h' h a_mark/R << ph [{tm}, {nm}]",A+fp+hp+hh+am-Rf,p+hh)
                lt(S_,"[outer] 104b A f'(h'/tau) u_m^3 << ph",A+fp+hp-tau+3*um,p+hh)
                lt(S_,"[outer] 104b A f'(h'/tau) N h d^2 u_m^4 << ph",A+fp+hp-tau+1+hh+2*dd+4*um,p+hh)
                lt(S_,"[outer] degree N h d^2 u_m^4 << 1 (row test on the shells u<=2 u_m d/y)",1+hh+2*dd+4*um,F(0))
                lt(S_,"[outer] u_m << 1",um,F(0))
                lt(S_,"[outer] exclusion non-empty at y=d: y/h <= 2u_m d/y, i.e. d/h <= u_m",dd-hh,um)
                # window for the exponent of u_m: lower from 104c (q/(h d u_m) term), upper from 104b
                ulo=A+fp+hp+hh+(q-hh-dd)-Rf-(p+hh)
                uhi=min((p+hh-(A+fp+hp-tau))/3,(p+hh-(A+fp+hp-tau)-(1+hh+2*dd))/4)
                lt(S_,"[outer] u_m inside its window (lower end, from q/(h d u_m))",ulo,um)
                lt(S_,"[outer] u_m inside its window (upper end, from the two tube counts)",um,uhi)
                print(f"  info [F104] window for the exponent of u_m: ({float(ulo):.6f}, {float(uhi):.6f}), u_m={float(um):.6f}")

def sec_F112():
    S_="F112"
    hh=h                      # inner level h_in = -260880
    dpl=-(1+hh)/2; r=dpl-e(11500); Dc=2*hh+q-2*r; Bq=q-2*Rf; b_=F(-9,100); Dsc=F(-1,3)
    mu_w=F(1,3)+hh+F(2,3)*W
    lt(S_,"R<<r",Rf,r); lt(S_,"r<<d",r,d); lt(S_,"(p/N)^{1/3}=D p^{1/3} << q/r^2 (ext:max at radius r)",Dsc+p/3,q-2*r)
    lt(S_,"Delta_c<<rho",Dc,rho); lt(S_,"Delta_c/h<<b",Dc-hh,b_)
    lt(S_,"ext:max at r: N r^3<=1",1+3*r,F(0)); lt(S_,"ext:max at r: N h r^2<=1",1+hh+2*r,F(0))
    lt(S_,"ext:max at r: p q/r^2<<1",p+q-2*r,F(0))
    lt(S_,"ext:max at r: p^3 q^2 h^2/r^4<<h (l=V=h)",3*p+2*q+2*hh-4*r,hh)
    lt(S_,"bias of the smoothed density: h^2 R<<Delta_c = h^2 q/r^2",Rf,q-2*r)
    lt(S_,"N h^3 (R+r) << p h",1+3*hh+max(Rf,r),p+hh)
    lt(S_,"N h^3 R << p h",1+3*hh+Rf,p+hh); lt(S_,"N h^3 r << p h",1+3*hh+r,p+hh)
    lt(S_,"h-ball: (h q/r^3) h^2 R << h  (row sums times displacement)",3*hh+Rf+q-3*r,hh)
    lt(S_,"slow omitted part: N rho b^4 << p",1+rho+4*b_,p)
    lt(S_,"signed mean: N h rho R/b << p h",1+hh+rho+Rf-b_,p+hh)
    lt(S_,"signed mean: N h rho (rho/R)^8 << p h",1+hh+rho+8*(rho-Rf),p+hh)
    lt(S_,"signed mean: p J_* = p q rho/R^2 << p h",p+q+rho-2*Rf,p+hh)
    lt(S_,"mean row at cutoff r not smaller than at d_+: q/d_+ << q/r (r<<d_+)",q-dpl,q-r)
    lt(S_,"centring qh << q/r",q+hh,q-r)
    lt(S_,"position integral: h N h^2 q/r << p h",hh+1+2*hh+q-r,p+hh)
    for beta in betas:
        eps=-beta; M=q-2*eps
        lt(S_,f"p h^2 R M q/r^3 << p h (beta={beta})",p+2*hh+Rf+M+q-3*r,p+hh)
        for nm,mu in (("narrow",F(0)),("wide",mu_w)):
            pp=p+mu
            lt(S_,f"conc1 p_+ q h (N h + p B/r^2) << N h q/r [{nm}, beta={beta}]",pp+q+hh+max(1+hh,p+Bq-2*r),1+hh+q-r)
            lt(S_,f"conc2 p_+ q h^2 N h (N h + p B/r) << (N h q/r)^2 [{nm}, beta={beta}]",pp+q+2*hh+1+hh+max(1+hh,p+Bq-r),2*(1+hh+q-r))
            lt(S_,f"variance M Delta_c N h^2 q/r << p h^2 [{nm}, beta={beta}]",M+Dc+1+2*hh+q-r,p+2*hh)
        lt(S_,f"Bernstein cap s_*^2 << h (beta={beta})",q-eps,hh)

if __name__=="__main__":
    sec_F88(); sec_F107(); sec_F71(); sec_F44(); sec_F119(); sec_F116(); sec_F23(); sec_F102(); sec_M10(); sec_F106b(); sec_F97_F104(); sec_F112()
    import enum_f109_f110 as EN            # exhaustive shape/pattern enumeration for F109, F110
    r_en = EN.run()
    for l in EN.LOG:
        if "incidence at" not in l: print(l.replace("  ok   ","  ok   [F109/F110] ").replace("  FAIL ","  FAIL [F109/F110] "))
    ok &= r_en
    print("ALL OK" if ok else "SOME FAILED"); sys.exit(0 if ok else 1)
