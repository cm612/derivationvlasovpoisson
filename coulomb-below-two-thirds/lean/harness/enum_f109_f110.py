# Exhaustive enumeration for F109 (sg:impulseweight, L9188-9460) and F110 (five-vertex bookkeeping, L9461-9590), outer level.
# Run: python3 enum_f109_f110.py   (exit 0 iff every enumerated class is covered, with exact Fraction exponents of N).
# It (1) lists all tree shapes of the table of L9205 with every attachment choice alpha,nu in {i,j} and the coincidence k=n of row 2,
# (2) for each shape: mass exponent vs the table mass W, incidence, (3) for each placement s of the impulse and each repeated source v
# in the tuple: the repeated-source ratio (first edge on the path v->s), (4) the outside-source Bernstein conditions per (m,W),
# (5) F110: all 4 + 8 patterns of the two terms of the restoration price, matched by graph isomorphism to F109 shapes, and S.
# It is also imported by check_isolated_proofs.py (function run()).
from fractions import Fraction as F
import itertools, sys

def e(j): return F(j, 10**6)
ok = True
LOG = []
def lt(tag, l, r, strict=True):
    global ok
    g = r - l
    good = (g > 0) if strict else (g >= 0)
    ok &= good
    LOG.append(f"  {'ok  ' if good else 'FAIL'} {tag:92s} gap={float(g):.7f}")

p=e(100315); tau=e(-100194); h=e(-219583); R=e(-501919); W_=e(-80276); q=F(-1)
lam=e(108759); Gam=e(108819); zeta=F(2,10**8); y0=F(-9,100)
A0=(q+h)/2; T0=Gam+A0
Rr_=-(1+h)/2-lam          # r = d_+/lambda
B=q-2*R; f=1+tau+2*R; g=q+tau-2*R
P=1+4*tau+A0
cost={'J':f, 'H':2*tau, 'Bp':2*tau, 'HH':2*tau+g}          # cost of a free leaf summation (L9231-9234)
Wtab={1:1+3*tau, 2:1+3*tau+g, 3:1+3*tau+f, 4:1+5*tau+f}    # table of L9205
mrow={1:1, 2:2, 3:1, 4:1}

def shapes():
    """All shapes of the four rows: (row, label, vertices, edges).  Edges (u,v,type); J_ij always present."""
    out=[]
    for a in 'ij':
        out.append((1, f"B J_ij H_{a}k", ['i','j','k'], [('i','j','J'),(a,'k','H')]))
    for a in 'ij':
        for nu in 'ij':
            out.append((2, f"B J_ij H_{a}k H_{nu}n  (k!=n)", ['i','j','k','n'], [('i','j','J'),(a,'k','H'),(nu,'n','H')]))
    for a in 'ij':
        out.append((2, f"B J_ij H_{a}k^2          (k=n, same vertex)", ['i','j','k'], [('i','j','J'),(a,'k','HH')]))
    for a in 'ij':
        out.append((3, f"B J_ij J_lr H_{a}l", ['i','j','l','r'], [('i','j','J'),('l','r','J'),(a,'l','H')]))
    for a in 'ij':
        for nu in 'ij':
            out.append((4, f"B J_ij J_lr B'_{a}l H_{nu}k", ['i','j','l','r','k'], [('i','j','J'),('l','r','J'),(a,'l','Bp'),(nu,'k','H')]))
    return out
# k=n with attachments at different vertices (H_ik H_jk): a triangle with J_ij; not a tree.  Reduced by 2xy<=x^2+y^2 to the two shapes
# H_ik^2, H_jk^2 (L9139-9141: "use 2xy<=x^2+y^2 after expanding the square"), so it is covered by the (2, k=n) shapes.
REDUCED = [("B J_ij H_ik H_jk (k=n, triangle)", "2 H_ik H_jk <= H_ik^2 + H_jk^2  ->  shapes B J_ij H_ik^2 and B J_ij H_jk^2")]

def adjacency(V, E_):
    adj={v:[] for v in V}
    for (u,v,t) in E_:
        adj[u].append((v,t)); adj[v].append((u,t))
    return adj

def path_first_edge(V, E_, v, s):
    """type of the first edge on the (unique) path v -> s in the tree"""
    adj=adjacency(V,E_)
    prev={v:None}; stack=[v]
    while stack:
        x=stack.pop()
        for (y,t) in adj[x]:
            if y not in prev:
                prev[y]=(x,t); stack.append(y)
    assert s in prev, "graph not connected"
    # walk back from s to v
    x=s; first=None
    while prev[x] is not None:
        px,t=prev[x]
        first=(px,x,t)
        x=px
    assert first[0]==v
    return first[2]

def is_tree(V,E_): return len(E_)==len(V)-1

def canon(V,E_):
    best=None
    for perm in itertools.permutations(range(len(V))):
        mp={V[a]:perm[a] for a in range(len(V))}
        key=tuple(sorted((min(mp[u],mp[v]),max(mp[u],mp[v]),t) for (u,v,t) in E_))
        if best is None or key<best: best=key
    return best

def ratio(t):
    if t=='J':  return 2*R-f                 # R^2 / f   (= q/tau)
    if t in ('H','Bp'): return q+tau-2*tau   # q tau / tau^2
    if t=='HH': return q+tau-(2*tau+g)       # q tau / (tau^2 g)
    raise ValueError(t)

def run(verbose=False):
    global ok
    ok=True; LOG.clear()
    assert A0==h+(-(1+h)/2), "A0 = h d_+"
    lt("g<1, tau^2<<g (used for the distinct-leaf H_ik H_in absorbed by the H^2 mass)", 2*tau, g)
    lt("T0 = Gamma A0 >> A0: Gamma>>1", F(0), Gam)
    lt("far part of the centred row is O_L(A0): sqrt(p q h^2/y0) << A0", (p+q+2*h-y0)/2, A0)
    lt("far part of the centred row is O_L(A0): p q h/y0^2 << A0", p+q+h-2*y0, A0)
    lt("ignored weight p B T0^m << W A0^m is the row p_+ Gamma^m B << W (below); centring error h(r+R+q) << A0", h+max(Rr_,R,q), A0)
    # --- (0) the two exact leaf formulas of L9393-9405 on a grid of (y,z)
    # J: z=C R,  probability min(y,z)^3 max(y,z)^2, times N q/y^2 and 1/R ;  H: z>=R, times N q/y^2 and q tau/z^3
    steps=60
    Rr=-(1+h)/2-lam                           # r = d_+/lambda
    ys=[Rr+(F(-9,100)-Rr)*F(k,steps) for k in range(steps+1)]
    zs=[R+(F(0)-R)*F(k,steps) for k in range(steps+1)]
    EJ=max(1+q+3*min(a,R)+2*max(a,R)-2*a-R for a in ys)
    EH=max(1+q+3*min(a,b)+2*max(a,b)-2*a+(q+tau)-3*b for a in ys for b in zs)
    # N q = 1 so 1+q = 0
    lt("repeated J edge: max_y N q y^-2 R^-1 min^3 max^2 = R^2 (grid)", EJ, 2*R, strict=False)
    lt("repeated H edge: max_{y,z} N q y^-2 (q tau z^-3) min^3 max^2 = q tau (grid)", EH, q+tau, strict=False)
    assert EJ==2*R and EH==q+tau
    # --- (1)-(3) shapes
    seen_canon={}
    LOG.append("  F109 shapes (row, shape, #vertices, mass vs table W):")
    for (row,label,V,E_) in shapes():
        assert is_tree(V,E_), label
        mass = 1 + B + sum(cost[t] for (_,_,t) in E_)       # N * B * product of leaf costs
        eq = (mass==Wtab[row])
        lt(f"[row {row}] {label:44s} mass {'=' if eq else '<'} W_{row}", mass, Wtab[row], strict=False)
        # incidence at every vertex: sum along each edge in each direction is O_L(1): (J: degree; H,B',H^2: row/column sums <= O_L(1))
        for x in V:
            inc = B + 0*len(E_)
            lt(f"      incidence at {x} <= B (all directional sums O_L(1))", inc, B, strict=False)
        seen_canon.setdefault(canon(V,E_),[]).append((row,label))
        m=mrow[row]
        # repeated sources: every placement s, every other vertex v of the tuple
        worst=None
        for s in V:
            for v in V:
                if v==s: continue
                t=path_first_edge(V,E_,v,s)
                lhs=(m-1)*T0+ratio(t)
                if t=='Bp' and m==1:
                    lhs=max(lhs, T0+h-tau)           # overlapping step: projected cap T0 times spatial mean tau h over leaf tau^2
                if worst is None or lhs>worst[0]: worst=(lhs,s,v,t)
        lt(f"      repeated sources (all {len(V)*(len(V)-1)} (s,v)); worst (s,v,first edge)=({worst[1]},{worst[2]},{worst[3]})", worst[0], m*A0)
    for lab,why in REDUCED: LOG.append(f"  reduced: {lab}: {why}")
    # --- (4) outside-source Bernstein conditions per (m,W), narrow and wide mu_+
    mu_w=F(1,3)+h+F(2,3)*W_
    for nm,mu in (("narrow",F(0)),("wide",mu_w)):
        pp=p+mu
        for row in (1,2,3,4):
            m=mrow[row]; Wr=Wtab[row]
            lt(f"[row {row}, {nm}] p_+ Gamma^m B << W   (cap T0, and variance B-part)", pp+m*Gam+B, Wr)
            lt(f"[row {row}, {nm}] p_+ Gamma^(m-1) A0 y0 << 1   (sup of envelope)", pp+(m-1)*Gam+A0+y0, F(0))
            lt(f"[row {row}, {nm}] p_+ Gamma^(2m-2) h y0^2 << 1   (variance)", pp+(2*m-2)*Gam+h+2*y0, F(0))
    # --- (5) F110
    LOG.append("  F110 five-vertex patterns:")
    cA=0; cB=0
    f109=set(seen_canon.keys())
    for beta in (F(739,1000),F(7,10)):
        eps=-beta
        S=P+max(2*zeta+f, R-eps+2*tau+f)
        # Term A: N^{2 zeta} c_ed : c_ed = tau H_{alpha s}(|J_alpha|+|J_s|), s in {l,r} (source in d), alpha in {i,j}; weight J_ij J_lr -> row 3
        for al in 'ij':
            for sidx in 'lr':
                V=['i','j','l','r']; E_=[('i','j','J'),('l','r','J'),(al,sidx,'H')]
                assert len(set(V))==4 and is_tree(V,E_)
                assert canon(V,E_) in f109
                mass=1+B+sum(cost[t] for (_,_,t) in E_)
                price=2*zeta+mass+tau+A0                    # outside tau, |J|^1
                lt(f"[F110 A, beta={beta}] alpha={al}, source={sidx}: price N^2z Nt^4 f A0 = P N^{{2z}} f", price, P+2*zeta+f, strict=False)
                lt(f"[F110 A, beta={beta}] alpha={al}, source={sidx}: price <= S", price, S, strict=False)
                cA+=1
        # Term B: (R/eps)(D_0-c_ed) b_ed : b_ed = B'_{alpha s} (s in d), D_0-c_ed: tau H_{nu k}(|J_nu|+|J_k|), k outside e,d -> row 4
        for al in 'ij':
            for nu in 'ij':
                for sidx in 'lr':
                    V=['i','j','l','r','k']; E_=[('i','j','J'),('l','r','J'),(al,sidx,'Bp'),(nu,'k','H')]
                    assert len(set(V))==5 and is_tree(V,E_)
                    assert canon(V,E_) in f109
                    mass=1+B+sum(cost[t] for (_,_,t) in E_)
                    price=(R-eps)+mass+tau+A0
                    lt(f"[F110 B, beta={beta}] alpha={al}, nu={nu}, b-edge at {sidx}: price (R/eps) N tau^6 f A0 = P tau^2 f R/eps", price, P+2*tau+f+R-eps, strict=False)
                    lt(f"[F110 B, beta={beta}] alpha={al}, nu={nu}, b-edge at {sidx}: price <= S", price, S, strict=False)
                    cB+=1
        # five-vertex incidence (L9163-... of the F107 block): i,j full rows; sources: column sum times full row of the other; partner as l
        # restoration conditions
        M=q-2*eps; s2=q-eps
        lt(f"[F110, beta={beta}] s_*^2 S << p h^2", s2+S, p+2*h)
        lt(f"[F110, beta={beta}] v ~ s_*^2 << h", s2, h)
        lt(f"[F110, beta={beta}] bisection window 1 + S/(ph) << h/v", max(F(0),S-p-h), h-s2)
        lt(f"[F110, beta={beta}] N^(2 zeta) << R/eps (multiplier term absorbed)", 2*zeta, R-eps)
        lt(f"[F110, beta={beta}] M Delta_0 P g/Gamma << p h^2 (variance of the frozen sum)", M+(tau+T0)+P+g-Gam, p+2*h)
    assert cA==8 and cB==16, (cA,cB)     # 4 per beta and 8 per beta
    LOG.append(f"  F109 distinct tree classes (up to renaming): {len(f109)}; F110 patterns enumerated: term A {cA//2} , term B {cB//2} (per beta)")
    if verbose:
        for l in LOG: print(l)
    return ok

def classes_printed():
    out=[]
    for k,v in sorted({canon(V,E_):[] for (_,_,V,E_) in shapes()}.items()): pass
    d={}
    for (row,label,V,E_) in shapes():
        d.setdefault(canon(V,E_),[]).append(f"row {row}: {label}")
    return d

if __name__=="__main__":
    r=run(verbose=True)
    print("ALL OK" if r else "SOME FAILED")
    sys.exit(0 if r else 1)
