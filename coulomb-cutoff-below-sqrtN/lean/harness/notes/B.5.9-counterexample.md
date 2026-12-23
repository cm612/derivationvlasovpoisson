# Analytic obstruction to the frozen deterministic slow-pair statement

This document is a mathematical counterexample, not a Lean proof of negation. It does not invalidate
Proposition 6, whose formal proof uses a two-radius probabilistic argument.

## Parameters

Parameters: repulsion ω=1, maxCutoffKernel with C0=4, β=1/2, ε=N^-1/2, η=N^-1/4=L^-10.5, δ_N=ε/η→0
(not deltaPath=0.001). Fix T=24, ts=12, H=1, a=0, LJ=T, Δ=1, Cc=1; choose global scale U=L^-4.73
(k=0, ≤R=L^-4.26). Then zStar=.47, θ=.725, Sslow=η L^.726, Vcut=L^(-14.915/3)≫η, b=L^-12.5<η. All
N≥2 scale requirements exact. Let fixed smooth positive W=fin normalized
exp(-sqrt(1+|x|²)-sqrt(1+|v|²)), with any n>3, standard mollifier and admissible Cg. Classical
global VP and characteristics exist for this short datum by the standard result used by manuscript;
it is a long datum (no need to assume global existence is fully formalized). Field and its Lipschitz
bounds on [0,T] are finite. Transport of exponential phase tails and bounded E imply ρ_t(x)≤C_T
exp(-c_T|x|) and sup_t |E(t,x)|→0 as |x|→∞. Choose translations R_N large enough that reference
fields ≤N^-3 over all the small windows needed below, including far padding.

## Configuration and reference paths

Configurations in one spatial direction e1 (collinear ODE remains collinear). In physical
coordinates relative to common R_N: slow j at 0, k at 3η, l at 3η+ε, each with zero velocity. Fourth
label i is at -18U/19 with velocity U/19 towards j, so initial phaseDist(i,j)=U exactly and its free
path passes j at t=18∈[0,T] (after ts); reference paths differ from free paths by O_T(N^-3), so i,j
meet within η on [0,T] and j∈partners with Cc=1. Pad remaining N-4 labels at fixed collinear
positions at least N^3 away from each other and the active cluster, also on far positive side of
R_N, zero velocities. Up to ts, i stays ≥cU from the slow cluster: a continuity bootstrap assumes
slow displacements≤30η, i deviation from free path≤U/100, pad displacements≤1. External force per
slow particle from i is O(1/(NU²)), from pads O(N^-6), hence o(η); force on i also O(1/(NU²)), each
pad O(N^-6). Integrate to improve i and pad bounds; slow improvements follow from energy below. With
small reference fields their total error sum is O(η)+O(1/(NU²))+O(N^-2). On [0,T] the slow reference
j,k,l stay near initial positions by O_T(N^-3), while i free motion differs by O_T(N^-3). For
¬VerySlow of j, k,l reference positions remain >η from j at ALL s∈[0,T] (initial 3η), i has phase
distance U≫S, pads much farther. Thus no witness for Cc=1.

## Actual dynamics and stopping hypotheses

Scaled slow coordinates q_j=(x_j-R_N)/η, etc., scaled velocities u_j=v_j/η, time unchanged. Force
between slow labels is F_δ(q)=δ q/max(|q|,δ)^3. Nonnegative pair potential P_δ=δ/|q| outside core,
3/2-q²/(2δ²) inside. Initially slow energy .5 sum u² + sum P_δ = 1+O(δ), because k-l separation δ.
Its derivative is only external work, ≤C o(1) sqrt(E), hence ≤1.1 for 0≤t≤12 for N large (by
continuity/bootstrap). No two slow particles cross since P_δ(0)=1.5, and |u|≤sqrt(2.2)<1.5 (strictly
improves slow displacement bootstrap: 12*1.5=18<30). This shows actual slow-reference phase
distances O_T(η), uniformly, small i/pad errors. Fixed Cs large (e.g.100) works. For logRatio on
this deterministic configuration: F_N along flow constant product fin(initial marks), positive;
g0≥fin/(1+Cg/N). Bounded log gradient of fin and uniform inverse characteristic Lipschitz bound give
λ(t)≤Cg+C sum_i d(actual_i,ref_i)=Cg+O(η) uniformly up to ts. Thus BeforeStop for any fixed B>0 and
N large since p grows. All quantified hypotheses of the deterministic claim satisfied. No
probabilistic typicality needed.

## The impulse and the contradiction

On initial fast time τ=t/δ, use rescaled k,l positions (q-3)/δ, velocities u. Their equations
converge on every fixed τ interval to isolated two-body cutoff repulsion with initial separation 1
and velocities 0; other slow j at distance ≈3 and external acceleration are negligible on this
scale. For the limiting separation r≥1, r''=2/r², r'^2=4(1-1/r); choose finite A where r'>1.6, hence
u_k<-0.8, u_l>0.8. For large N at t0=Aδ use inequalities u_k<-.75, u_l>.75. Ordering is preserved
throughout by energy argument. For t≥t0, l receives nonnegative slow accelerations (j,k to its
left), so u_l≥.75-o(1), q_l≥3-o(1). j receives nonpositive slow accelerations and starts stationary
so q_j≤o(1); consequently j-l distance≥2, its total scaled impulse ≤O(δ). If total j-k absolute
scaled impulse I=∫_0^12 |F_δ(q_j-q_k)|dt<.1, then from t0 onward u_k≤-.75+.1+o(1)≤-.60 (l
contributes nonpositive force to k, j contributes at most I by symmetry), u_j≥-.1-o(1)≥-.15 (j-l
negligible). Gap q_k-q_j starts ≈3 at t0 and decreases by at least .45 per unit time, crossing
before ts=12, contradiction. Hence I≥.1 for N sufficiently large. All slow relative velocities
O(η)≪Vcut. G=χ(2|x|/b) Kε, equals Kε on |x|≤b/2; absolute scaled impulse lost by truncation ≤4T/(N
b² η)=O(L^-6.5)→0; hence pairImpulseBelowV≥.05η. In slowKernel, integral term identically zero
because Hη>b; second term ≤η²/S=η L^(-.726) regardless of Ck, since max S d≥S. For every fixed
Ck,Cdom, large N violates claimed domination. This is an analytic counterexample to the arbitrary Cc
deterministic leaf, not to the manuscript's sufficiently large constants or Proposition 6.

The row-sum deterministic statement fails as well. For fixed comparison constant Ck, the extra label
i has initial phase distance U with U/V→∞; padding labels have even larger phase distances. Thus
these terms vanish and the row sum is bounded by 2η²/S.

The checked two-radius argument enlarges the exclusion geometry while preserving the count budget;
there is no need to change the headline theorem.
