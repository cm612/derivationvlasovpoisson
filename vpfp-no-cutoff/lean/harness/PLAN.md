# PLAN (Phase 1) for Part C: VPFP without cutoff (package `vpfp_chaos`, library `VPFPChaos`)

Sources: `VPFP-rev1.tex` (L = line in rev1), `VPFP-occupation.tex` (O = line in the note). Mathlib checked: v4.37.0, rev
`b19a33db`, at `coulomb-cutoff-below-sqrtN/lean/.lake/packages/mathlib/Mathlib` (paths below are relative to it). Part A = `coulomb-cutoff-below-sqrtN/lean/CoulombCutoff`.
Difficulty: L = low (<150 lines), M = medium (150-800), H = high (>800 or new theory). Sizes are Lean lines, +-50%.
Constants: p=256, p'=p/(p-1), d0=3/p'=765/256, L=log N, r*=(NL)^-1, R=N^-13/20, D=N^-3/8, b=N^-2/3, a=2c/N.

## 0. Summary of the recommendation (details in sections 2, 4)
1. The paper uses stochastic calculus in six places only (section 4). In every case the noise is ADDITIVE and the drift is, up to the
   lifetime, locally Lipschitz. So the particle system is a random ODE `Y'=drift(X,t)`, `Y=V-sqrt(2 sigma) w(t)`, driven by a continuous
   path `w`: existence, uniqueness, lifetime, cemetery map, laws on path space need NO stochastic integral.
2. Itô formula is replaced by a "mesh Dynkin" lemma (Taylor in time steps h with Gaussian increments, weak Markov property of
   Mathlib's `IsPreBrownianReal.indepFun_shift`). Girsanov is replaced by a discrete Girsanov (Gaussian shifts, frozen drift, chain rule
   `klDiv_compProd_eq_add`) plus lower semicontinuity of relative entropy (Donsker-Varadhan). Estimated 5-6k lines against
   12-20k for general stochastic integral + Itô + Girsanov (not in Mathlib, section 3).
3. Brownian motion is a HYPOTHESIS (`IsWienerMeasure W`), not constructed (Mathlib has `IsBrownianReal` but no existence theorem).
   Optional late milestone: Levy-Ciesielski construction (~1.5k lines) for non-vacuity.
4. Staging: M1 = path-law statement for iid data (eq:claim); M2 = entropy case; M3 = forward-equation statement (hardest analytic tail); M4 =
   occupation note (k=o(N^{1/3})). Total estimate 58k lines without the occupation note, 62k with it (range 40-90k); Part A has 200k lines for comparison.

## 1. Inventory

### 1.1 Statements (headline and running text)
| id | L | content | deps | diff |
|---|---|---|---|---|
| T0 | 1-35,64-100 | Setting: Omega=X x R^3, X=R^3 or T^3, g=eps c/|x| (torus: zero-mean solution of -Lap g=4 pi eps c(delta0-1)), K=-grad g, SDE eq:sde (L81-88), O={X_i != X_j}, lifetime xi_N (maximal solution, exhaustion by compacts), PDE eq:pde (L91-94), probability solution (narrowly continuous distributional), bounded field, one-particle law P on C([0,T],Omega) | - | M (definitions) |
| T1 | 111-141 | Main Theorem. (a) T,C depend only on X,c,sigma,alpha,M_alpha,||f_in||_inf; unique probability solution f with bounded field on [0,T]. (b) mu_N=f_in^{xN}: for all N>=3, 1<=k<=N: P(xi_N<=T)<=C/log N and TV(P_N^(k),P^{xk})<=C(1/log N+sqrt(k) N^{-4/25}). (c) symmetric mu_N with sup_N H(mu_N|f_in^{xN})<inf: P(xi_N<=T)->0, TV->0 for k=o(N^{8/25}), empirical measure of paths -> P weakly in probability. (d) any probability solution nu_t of the forward equation of eq:sde (even only on O): sup_{t<=T} TV(nu_t^(k), f_t^{xk}) -> 0, same k range | all | H |
| T2 | 142-150 | Remark: xi_N=inf a.s. for repulsion; conditioning on survival changes the law by <=2P(xi_N<=T) in TV (running text, uses eq:claim) | T1b | L |
| L1 | 225-265 | Limiting equation, local theory: ||h||_B=||h||_1+||<v>^4 h||_p; ||rho_h||_{L1 cap Lp}+||K*rho_h||_inf <~ ||h||_B (Holder, K in L^{p'}_loc); free kinetic semigroup S_t: ||S_t h||_B<~||h||_B, ||S_t grad_v.h||_B<~t^{-1/2}||h||_B (also TV for finite measures); Duhamel map is a contraction (Lipschitz const <=C B sqrt T) on a ball of C([0,T],B) | Gaussian kernel Gamma_t, Young | H |
| L2 | 252-265 | Identification: marginals of the law with bounded field and any probability solution with this field solve the linear integral equation (test against backward free semigroup, remove cut-offs); TV uniqueness on short intervals; every probability solution with bounded field lies in C([0,T],B); uniqueness of the nonlinear solution (running text) | L1, S_t duality, Dynkin | H |
| L3 | 266-285 | Pathwise use of the limiting drift: A_{j,n}(t)=t^{3n/2}||grad^n h_j(t)||_B, recursion A_{j+1,n}<=C_n+C_n int (t-s)^{-1/2}A_{j,n}; Gamma(1+m/2) iteration; weak compactness | L1 | H |
| L4 | 282 | eq:lip: ||grad E_t||_inf <~ r^{1-3/p}t^{-3/2}+r^{-3/p}+1 <~ t^{-9/(2p)} in L^1(0,T), r=t^{3/2}/8 | L3 | M |
| L5 | 286-294 | f smooth for t>0 (all weighted derivatives; time derivatives via eq:pde; Sobolev) -- used for: continuity of E in (t,x), classical Dynkin on f | L3 | H |
| L6 | 295-323 | Remark (FW identification): any smooth probability solution h with local-L1 trace equals f. truncation u=h^||f_in||_inf supersolution; m_R; ||rho_q||_{13/3}<~m_R^{3/13}; ||E[q]||_inf<~1+m_R^{3/13}; int|E[h-q]|j<~m_R(1+m_R); m_R'<~(1+m_R)^2 | L1, FW (not needed if the class of the theorem is taken as in L2) | M-H |
| S1 | 332-347 | Scales and stops: Q(r)=(r v D)^-2, Q_i; iid bound eq:iid sup_t rho_t^{xN}(max Q_i>=A0)<=N exp(1-(A0-C)N^{1/4}) <~ N^-10 (Chernoff with e^u<=1+(e-1)u); initial discard cost O(N^{-1/4}) (pair at distance <=s has prob <=C s^3||rho0||_2^2) | Holder, Chernoff | M |
| S2 | 349-374 | Stopping time zeta (first of: pair at r<=r*, |V_i|>=M sqrt L, Q_i>=A, particle with two neighbours <=R, clock int_0^t W_N(X)ds = independent Exp(1), W_k=C* sum U_ij 1_{r<=R}); realisation by smooth extension below r*; compactness before stopping; eq:row sum_{j: r_ij>=R}U_ij<=1+A (L370) | random ODE, stopping times | M |
| S3 | 375-390 | Frame change eq:frame (X'=X-X_1(0)+Y+tB0, V'=V+B0, Y,B0 uniform on unit ball); unnormalised densities g_k(t) of the first k transformed particles on {t<zeta}; symmetry in labels | S2 | M |
| P1 | 406-523 | Proposition weights: Y_k(t)=int g_k^p w_k<=C0^k and ||J_{i,k}||_{L^p(w_k)}<~_A C0^{(k+1)/p}, w_k=omega(x_1)e^{lambda(t)H_k}, H_k=sum|v_i|^2+(2/N)sum g(x_i-x_j). Contains: initial bound (L420-431), cost of adding a particle (L432-456: int|K|^{p'}(w_k/w_{k+1})^{1/(p-1)}<~1 via |U|<~N^-2, eq:flux), hierarchy equation eq:marginal (L457-471, with exit measure nu_k>=0, clock factor), Lp estimate eq:test (L473-492), choice kappa->C*->T, justification in integrated form (L493-512: mollification, BV in time, chain rule for p-th power, commutator), Gronwall in descending order in k with y'=C_A y(1+y) | S2,S3,U3 | H |
| E1 | 526-538 | eq:dual: E[1_{t<zeta} h(Z'_{1:k})]<=C0^{k/p}(int_{A_k} h^{p'} w_k^{-1/(p-1)})^{1/p'} (Holder from P1) | P1 | L |
| E2 | 539-557 | Exit by Q_i>=A: mesh R/(10 M sqrt L), l=ceil L successive neighbours, Markov: O_M(N^-5) | E1 | M-H |
| E3 | 558-563 | Exit by matching failure: C_M sqrt L N^{3+3/p} R^{2d0-1}=O(N^{-1/5}) (exponent -571/2560); at 0: C N^3 R^{2d0} | E1 | M |
| E4 | 564-571 | Clock rings: P<=E int 1_{t<zeta}W_N<~N^{1+1/p}R^{d0-1}=O(N^{-1/4}) (exponent -1477/5120) | E1 | M |
| E5 | 572-582 | Speed exit: mesh N^-3, force <=C(NL)^2 before exit, Brownian maximum bound (O(N^-10)), speed hit prob <=C e^{-c1 M^2 L}; choose M | E1, BM maximal | M |
| A1 | 596-709 | Lemma angular (incoming test function): smooth 0<=Phi<=1, supp r<=r0, ||Phi||_*+||(D Phi)_+||_*+||grad_u Phi||_*<~d^2 (d=r* sqrt L), Phi>=e^{-4M^2}/2 at r=r*, z.u<=0, |u|<=2M sqrt L. Generator eq:generator (L612) in (r,s,l); Phi=chi(r) eta(s/B) F, F=(d^2/Theta)e^{-l^2/Theta}, Theta=d^2+8 sigma r^3/(3S); cancellation eq:cancel (L645) for s>=2r^gamma; derivative bounds (L655-693); outgoing cut-off one-sided bound (L675-690); norm integral, exponent 76/85<1 (L694-709) | calculus only | H (4k lines) |
| A2 | 710-738 | First approach: stopped Ito for Phi(z,u) up to zeta^T; int Phi g_2(0)+int int ((D Phi)_+g_2+|grad_u Phi||J|); eq:survive P(xi_N<=T)<=P(zeta<=T)<~N^{-1/5}+N^2d^2<~1/log N | A1, P1, U3 | H |
| A3 | 739-748 | Remark rep: repulsion, r*=(NL^2)^-1, P(xi_N<=T)<~N^{-1/5}, via hit probability C N^2 sqrt L r*^{d0-1}e^{-c'L^2} | E1 | M |
| C1 | 752-790 | Comparison paths: b=N^{-2/3}, tau_i=zeta ^ first time i has a neighbour <=b; Z~_i=Z_i up to tau_i, then force E_t(X~_i), same B_i; (pathwise uniqueness by eq:lip); delta_i, A(t)=2 sigma E int sum|delta_i|^2; Girsanov: Lambda_t=int delta dB+1/2 int|delta|^2, E Lambda_t=A/(4 sigma) (eq:likelihood); under Q comparison paths have law P^{xN}; eq:entropy H(Law_P(Z~_{[0,t]})|P^{xN}_{[0,t]})<=A(t)/(4 sigma) | L4, U5 | H |
| C2 | 792-810 | eq:labels: sup_t E m(t)<~N^2(b^3+b^{d0-1})<~N^2 b^{d0-1} (pair reaching b from outside 2b needs int|V_i-V_j|1_{b<=r<=2b}>=b) | E1 | M |
| C3 | 809-822 | eq:inner: E sum_{i in I}|N^-1 sum_j K_{b,D}(X_i-X_j)|^2<~b^{d0-4}+N^{1+1/p}D^{2(d0-2)}; ||K_D*rho_t-E_t||_inf<~D^{d0-2} | E1 | M |
| C4 | 823-905 | Centred force: Y_i, Schur test (deleting m columns costs Cm; missing means C(m+1)^2/N); random partition S1,S2 (probs 1/4,1/4,1/2), M_ij, V(x)=log E_* exp(q 1_G|M 1|^2); eq:thin (q/256)|Y|^2<=C+m log2+V; claim log E_{rho_t^{xN}} e^V<~D^-1: sign symmetrisation, Hsu-Kakade-Zhang Gaussian comparison E e^{q|M eps|^2}<=det(1-2q M*M)^{-1/2}<=e^{2q sum|M_ij|^2}, Heilmann-Lieb matching partition function Z(s) ((log Z)'>=(1-2sJ)sum w_e), E Z(1)<=exp(sum E|M_ij|^2)<=e^{C/D} | Part A Schur; new: matching polynomial, Gaussian trick | H (3k) |
| C5 | 906-934 | End of comparison: likelihood transfer E_P e^{V(X~(t))-Lambda_t}<=e^{C/D}; E_P|Y|^2<~A(t)+D^-1+E m; eq:close A'(t)<~A(t)+D^-1+N^2 b^{d0-1}+b^{d0-4}+N^{1+1/p}D^{2(d0-2)}<~A+N^{2/3+2/p}; Gronwall A(T)<~N^{17/25}; block superadditivity + Pinsker: TV<=C sqrt(k/N^{8/25}); adding 2P(zeta<=T)+2kE m(T)/N gives eq:claim | all above, Part A | M |
| C6 | 935-943 | Remark: any beta<1/3 with 2/p<1/3-beta (statement only; not needed) | - | skip |
| F1 | 949-974 | eq:transfer E_{P_N}W<=(C+log 2)/log(1+1/E_{P_N^o}W) from the entropy inequality and e^{aW}<=1+(e^a-1)W; lifetime assertion; block average psi_bar, E W^2<~k/N+TV(2k); empirical measures (k=1 and countable convergence-determining family) | Gibbs inequality, Part A | M |
| F2 | 976-1016 | Forward equation: testing against psi in C_c^inf(O) identifies a continuous representative; eq:dominate nu_t|_O >= P_{mu_N}(Z(t) in .,t<xi_N): smooth extension of drift on V, u_j(s,z)=E_z[psi(Z^(t-s))exp(-j int eta)], (d_s+L)u_j=j eta u_j, uniform smallness off V, w=phi_delta(u_j) subsolution, nu_t psi>=mu_N w(0)>=E[psi 1_{...}]-2 delta | backward Kolmogorov (regular flow), Dynkin | H |
| F3 | 1017-1025 | Kernel pushing P_N^(k) to nu_t^(k) (TV contraction): sup_t TV(nu_t^(k),f_t^{xk})<=TV(P_N^(k),P^{xk}) | F2 | M |
| F4 | 1026-1035 | Repulsion: H_N+C_N>=1+sum|v|^2, drift of H_N is 6 sigma N, stopping at energy levels, no collision at bounded energy, xi_N=inf a.s., eq:dominate becomes equality | Dynkin, F2 | M |
| O1 | O 57-97 | Occupation claim: for b<=h<=D, E int_0^{T^zeta}<u>1_{r<=2h}dt<~h^3; test Psi=psi(r/h)U+(1-psi(r/h))V, U=<u>q_h(5h-z.u q_h), V=C1 h q_r e^{beta|u|^2}Phi, q_y=(|u|^2+y^{2 delta})^{-1/2}, delta=1/16, beta=lambda0/(8p); eq:occ-star (O 93) | A1 | H (2k) |
| O2 | O 98-165 | inner part, outer part (exponents 244/255, 260/255-1/16), Ito, conclusion | O1 | H |
| O3 | O 166-190 | E m(t)<~N^2 b^2; E int r^-4 1_{b<=r<D}<~b^-1; A(T)<~N^{2/3}; TV<~P(zeta<=T)+sqrt(k/N^{1/3}); k=o(N^{1/3}) | C-series | M |

### 1.2 Claims in running text that the proofs use and that need their own Lean statements
| id | L | content | where used |
|---|---|---|---|
| R1 | 81-88,365 | existence/uniqueness of maximal solution of eq:sde for every initial point and every continuous noise path; lifetime; compact exhaustion | T0, S2, C1 |
| R2 | 365-368 | before zeta a path stays in a compact subset of O on bounded intervals | S2, P1 |
| R3 | 494-512 | at fixed N densities of stopped marginals are bounded, compactly supported after restriction to a large ball; Liouville (additive noise flow preserves phase volume pathwise) | P1 justification |
| R4 | 764-770 | comparison path Z~_i well defined: pathwise uniqueness for dV=E_t(X)dt+sqrt(2 sigma)dB with E_t Lipschitz of constant in L^1(0,T) (eq:lip), E bounded and continuous in (t,x) | C1 |
| R5 | 252-255 | existence/uniqueness in law of the limit process for bounded measurable field (Girsanov); covered by R4 if P is defined with the continuous representative (see D6) | T1 |
| R6 | 949-952 | H(P_N|P_N^o)<=H(mu_N|f_in^{xN}): same Markov kernel (needs measurability of z0 -> path law, section 2 D2-D3) | F1 |
| R7 | 1006-1011 | convexity/monotone phi_delta, subsolution property, uniform smallness of u_j away from V | F2 |

## 2. Formalisation decisions (with recommendation)

D1. Geometry. Always use positions in R^3 (`Pos := EuclideanSpace R (Fin 3)`, `Phase := Pos x Pos`, as in Part A `Setting/PhaseSpace.lean:23-29`).
Torus = Z^3-periodic data and periodic kernel on R^3; a path on the torus lifts uniquely to R^3 once the initial position lies in [0,1)^3, so laws and
TV on the torus path space equal those of the lifted paths (measurable bijection). Recommendation: `Geometry.whole | torus`, and `KernelData` with
`K = K_sing + R`, `R` smooth, odd, periodic, bounded with bounded derivatives (hypothesis). The paper's zero-mean Green function satisfies it; the Lean theorem is
then slightly more general. Existence of the zero-mean Green function: separate optional lemma (Ewald splitting, ~600 lines, low priority). Weight `omega=1` on the torus, `omega(x)=exp<x>` on R^3.
D2. Particle system (no stochastic integral). For `z0 : Config N` and noise path `w : Fin N -> C(R>=0, Pos)`, a solution on [0,t1) is
`Z=(X,V)` continuous with `X_i(t)=X_i(0)+int_0^t V_i`, `V_i(t)=V_i(0)+int_0^t F_i(X(s))ds+sqrt(2 sigma) w_i(t)`, `X(t) in O`. Equivalent
ODE `(X,Y)'=(Y+sqrt(2 sigma)w(t), F(X))` with `Y=V-sqrt(2 sigma)w`: continuous in t, locally Lipschitz in (X,Y) on `O`; Picard-Lindelof from
Mathlib (structure `IsPicardLindelof` in `Analysis/ODE/PicardLindelof.lean`; existence `Analysis/ODE/ExistUnique.lean:60`; uniqueness `ODE_solution_unique` `ExistUnique.lean:330`; Gronwall `Analysis/ODE/Gronwall.lean:235 dist_le_of_trajectories_ODE`); maximal solution by continuation (Part A
`Infra/Flow/GlobalSolution.lean`: `IsSolOn`, `IsSolOn.glue`, `exists_local_solution:81`, `IsSolOn.eq_of_lt:177`, pattern reusable for the time-dependent field).
`lifetime z0 w := sup {t1 | exists solution on [0,t1)}`; theorem: `lifetime>0`, uniqueness, `lifetime<inf -> Z(t) leaves every compact of O` (exhaustion).
Continuous dependence on (z0,w) on the open set `{lifetime>T}` (Gronwall on compacts) gives measurability of the cemetery map.
D3. Cemetery and path space. `CemPath T := C(Icc 0 T, Pos x Pos) ⊕ Unit` (measurable space `Sum`, `MeasureTheory/MeasurableSpace/Constructions.lean:853`;
Borel sigma-algebra on `C` by `MeasureTheory/Constructions/BorelSpace/ContinuousMap.lean:56`; `C(Icc 0 T, E)` is second countable, `Topology/ContinuousMap/SecondCountableSpace.lean:80`).
`pathMap T (z0,w) := if T < lifetime z0 w then (fun i => inl (path_i)) else (fun _ => inr ())`.
Law: `lawN mu W := (mu.prod W).map (pathMap T)` with `W : Measure C(R>=0, Fin N -> Pos)`. `P_N^(k)` = `map` by restriction to first k indices (`Fin.castLE`, as in
Part A `klDiv_marginal_mul_le`). `P(xi_N<=T) := lawN mu W {all inr}`. TV: `tvDist` of Mathlib
(`MeasureTheory/Measure/TotalVariation/Defs.lean:64`) equals the paper's `sup_{|psi|<=1}|int psi dnu|` (L^1 normalisation; Part A `Infra/Probability/Pinsker.lean:12`). H(mu|nu): `(klDiv mu nu).toReal` for probabilities.
D4. Brownian motion. Recommendation: the theorem quantifies over every `W` with `IsWienerMeasure W := forall finite I, W.map (restriction to I) = (projectiveFamily I)^{⊗ 3N}` and
`W (continuous paths)=1` (i.e. the law of independent `IsBrownianReal` coordinates, `Probability/BrownianMotion/Basic.lean:77,305`, `projectiveFamily` `BrownianMotion/GaussianProjectiveFamily.lean:85`). Results about
the particle laws are then independent of the probability space, as in the paper. The proof works on enlarged spaces (clock Exp(1), frame variables Y,B0)
by taking products with independent auxiliary measures (probability-free formulation: all objects are functions of `(z0,w,aux)`).
D5. Strong vs weak. Strong, pathwise (random ODE) solutions only. The theorem is about laws, so strong solutions on any space carrying the noise cover it; no weak-solution
or martingale-problem machinery. (The paper's uniqueness in law via Girsanov (L252) becomes pathwise uniqueness under (eq:lip).)
D6. One-particle law P. Define `P := (fin.prod W1).map (limitPath)` with the continuous representative `E_t(x)=int K(x-y) rho_t(dy)` (jointly continuous for t in [0,T] by L1/L3, since f in C([0,T],B), locally Lipschitz in x with constant in L^1(0,T) by eq:lip). Deviation from L99-101 (bounded Borel representative): recorded;
for the theorem it is harmless since a.e.-equal fields give the same law only through Girsanov, which we do not formalise; we only claim the canonical continuous representative.
D7. Probability solutions of the PDE. Definition: a curve `f_t` of probability measures on Omega, narrowly continuous, `rho_t` its position marginal, with a Borel field `E : [0,T] x X -> R^3` bounded,
`E_t(x)=int K(x-y)rho_t(dy)` at every `x` where the integral converges absolutely and `rho_t`-a.e., and for `phi in C_c^inf(Omega)`:
`f_t(phi)=f_in(phi)+int_0^t f_s(v.grad_x phi+E_s.grad_v phi+sigma Delta_v phi)ds`. (L93-96 leaves open whether f_t is a density; the proof uses measures with the TV estimate, L263-264.)
Uniqueness quantifies over all such curves.
D8. Forward equation for eq:sde (T1d). `nu : [0,T] -> Measure (Config N)`, narrowly continuous probability curve, `nu_0=mu_N`, for all `psi in C_c^inf(O)`:
`nu_t(psi)=mu_N(psi)+int_0^t nu_s(L psi)ds`, `L psi=sum v_i.grad_{x_i}psi+F_i.grad_{v_i}psi+sigma Delta_{v_i}psi`. Weaker hypothesis than "on Omega^N", as in L137-139. Conclusion: `forall k, sup_t TV(marg_k nu_t, f_t^{xk})` as in T1d.
D9. Quantification of the headline constants. `T,C` depend only on `(geom,c,sigma,alpha,M_alpha,Lambda)`: state `forall data parameters, exists T C, forall fin in DataClass alpha Malpha Lambda, ...` (uniform over the class; this is the faithful reading of L113-119).
D10. Staging inside the theorem: `main_iid` (b), `main_entropy` (c), `main_forward` (d), `main` = conjunction + (a). Each stage is a standalone theorem; the Lean main theorem is only the conjunction.

Headline theorem (Lean-like pseudocode):
```lean
structure KernelData where   -- geom, c, sigma > 0, eps = ±1, K : Pos -> Pos, K = -grad g; whole: g=eps c/|x|, K x = eps c |x|^-3 • x
  geom : Geometry; c σ : ℝ; eps : ℝ; (hc : 0<c) (hσ : 0<σ) (hε : eps=1 ∨ eps=-1)
  K : Pos → Pos;  hK : IsCoulombKernel geom eps c K     -- torus: K = sing + R, R smooth, odd, Z^3-periodic
def DataClass (G) (α Mα Λ : ℝ) : Set (Phase → ℝ) :=      -- bounded probability density, ‖f‖∞≤Λ, ∫exp(α|v|²)f ≤ Mα (periodic in x if torus)
def IsProbSolution (G) (T) (fin) (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos) : Prop   -- D7
def particleLaw (G) (N) (T) (μ : Measure (Config N)) (W : Measure C(ℝ≥0, Fin N → Pos)) : Measure (Fin N → CemPath T)   -- D3
def onePathLaw  (G) (T) (fin) (E) (W1 : Measure C(ℝ≥0, Pos)) : Measure C(Icc 0 T, Phase)
theorem vpfp_main (G : KernelData) (α Mα Λ : ℝ) (hα : 0<α) :
  ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ ∀ fin ∈ DataClass G α Mα Λ,
   -- (a) unique probability solution with bounded field on [0,T]
   (∃! f : ℝ → Measure Phase, ∃ E, IsProbSolution G T fin f E ∧ BddField E) ∧
   ∀ (f E) (hf : IsProbSolution G T fin f E ∧ BddField E) (P := onePathLaw G T fin E W1),
   ∀ N (W : Measure C(ℝ≥0, Fin N → Pos)), IsWienerMeasure W →
   -- (b) iid data
   (∀ N ≥ 3, ∀ k, 1 ≤ k → k ≤ N →
      (particleLaw G N T (Measure.pi fun _ => fin.toMeasure) W) {all † } ≤ C / log N ∧
      tvDist (marg k (particleLaw …)) (Measure.pi fun _ : Fin k => P) ≤ C * (1/log N + √k * N^(-(4/25:ℝ)))) ∧
   -- (c) entropy data
   (∀ μ : ∀ N, Measure (Config N), Symmetric μ → (⨆ N, klDiv (μ N) (fin^⊗N)).toReal < ∞ →
      Tendsto (fun N => lifetimeFailure (μ N)) atTop (𝓝 0) ∧
      (∀ k : ℕ → ℕ, (fun N => (k N:ℝ)) =o[atTop] (fun N => (N:ℝ)^(8/25:ℝ)) → Tendsto (fun N => tvDist (marg (k N) …) (P^⊗k N)) atTop (𝓝 0)) ∧
      ∀ φ ∈ BCF, ∀ ε>0, Tendsto (fun N => (particleLaw …) {|⟨emp,φ⟩ - P φ| > ε}) atTop (𝓝 0)) ∧
   -- (d) forward equation (any narrowly continuous probability solution, imposed only on O)
   (∀ μ symmetric, entropy-bounded, ∀ ν, IsForwardSol (μ N) (ν N) → ∀ k=o(N^(8/25)), Tendsto (sup_t tvDist (marg k (ν N t)) (f t)^⊗k) → 0)
```
(Quantification of N,W inside (b)-(d) is `∀ N W`; `T,C` are chosen before `fin`.) Everything in the statement except `W` and `DataClass` is a definition from D2-D8.
Known deviation list (to be declared in `DECISIONS.md`): D1 torus kernel as hypothesis; D4 Wiener measure as hypothesis; D6 continuous representative; D7 measure-valued solutions.

## 3. What Mathlib v4.37 has (names confirmed by grep; file:line)
| need | status | where |
|---|---|---|
| Brownian motion | predicates only: `IsPreBrownianReal` (structure), `IsBrownianReal` (cont paths a.s.), covariance, independent increments, scaling/inversion, weak Markov `IsPreBrownianReal.indepFun_shift` | `Probability/BrownianMotion/Basic.lean:77,305,256` |
| existence of BM / Wiener measure / Kolmogorov-Chentsov | MISSING. Only the finite-dim family `projectiveFamily` (`BrownianMotion/GaussianProjectiveFamily.lean:85`, `isProjectiveMeasureFamily_projectiveFamily:197`) and the hypothesis class `IsKolmogorovProcess` (`Probability/Process/Kolmogorov.lean:58`, no continuous-modification theorem) | |
| Kolmogorov extension | present: `projectiveLimit` (`MeasureTheory/Constructions/KolmogorovExtension.lean:119`), `isProjectiveLimit_projectiveLimit:130`; Ionescu-Tulcea `Kernel.traj` (`Probability/Kernel/IonescuTulcea/Traj.lean:520`); `Measure.infinitePi` (`Probability/ProductMeasure.lean:361`) | |
| martingales | discrete-index in practice: `Martingale/Submartingale/Supermartingale` for any `Preorder` index (`Probability/Martingale/Basic.lean:49-70`) but Doob maximal inequality `maximal_ineq` (`Martingale/OptionalStopping.lean:145`), optional stopping, upcrossing and convergence are for `ℕ` only | |
| filtrations / stopping times | `Filtration ι m` (`Process/Filtration.lean:50`), `rightCont` (`:270`), `IsStoppingTime f τ` for any `Preorder` (`Process/Stopping.lean:76`, `τ : Ω → WithTop ι`), `stoppedValue:806`, `stoppedProcess:844`; hitting times only discrete (`Process/HittingTime.lean:39,53,70`); `IsLocalizingSequence`/`Locally` definitions only (`Process/LocalProperty.lean`) | |
| stochastic integral, quadratic variation, Itô formula, Girsanov, local martingales, Levy characterisation | MISSING (grep for stochastic integral/Ito/Girsanov/quadratic variation/Cameron: 0 hits except `LocalProperty.lean`) | |
| Gaussian measures | `gaussianReal`, density, `rnDeriv_gaussianReal` (`Probability/Distributions/Gaussian/Real.lean:266`), `gaussianReal_map_add_const:309`, `gaussianReal_conv_gaussianReal:642`; `IsGaussian` (`Gaussian/Basic.lean:47`), `stdGaussian`, `multivariateGaussian` (`Gaussian/Multivariate.lean:66,167`), Gaussian processes and independence from zero covariance (`IsGaussianProcess/Independence.lean:68,95,107`) | |
| sub-Gaussian | `HasSubgaussianMGF` (`Probability/Moments/SubGaussian.lean:88,143`) | |
| relative entropy | `klDiv` (`InformationTheory/KullbackLeibler/Basic.lean:58`), `klDiv_eq_zero_iff:374`, `toReal_klDiv`, chain rule `klDiv_compProd_eq_add` (`ChainRule.lean:206`), `klDiv_compProd_left:184`, data processing `klDiv_map_le` (`DataProcessing.lean:161`), `klDiv_trim_le:181`, `klDiv_comp_right_le:187`; tilting `Measure.tilted` with `llr_tilted_left` (`MeasureTheory/Measure/LogLikelihoodRatio.lean:179`) | |
| Pinsker, Donsker-Varadhan, KL lower semicontinuity, KL of Gaussian shifts, tensorisation `klDiv_pi` | MISSING in Mathlib (Part A has Pinsker and block superadditivity, section 5) | |
| total variation | `tvDist`, `etvDist`, `tvDist_triangle`, finite-partition formula (`MeasureTheory/Measure/TotalVariation/Defs.lean:64,129,204`) | |
| Radon-Nikodym on kernels | `Kernel.rnDeriv` machinery (`Probability/Kernel/RadonNikodym.lean`, `Composition/RadonNikodym.lean`); no Radon-Nikodym theorem on path space beyond general `Measure.rnDeriv` | |
| weak convergence / Prokhorov | Portmanteau (`MeasureTheory/Measure/Portmanteau.lean:177,244,468`), tightness (`Measure/Tight.lean:56`), Prokhorov (`Measure/Prokhorov.lean`), convergence in distribution (`Function/ConvergenceInDistribution.lean:197`); Polish/Borel structure on `C(X,Y)` | |
| ODE | Picard-Lindelof `IsPicardLindelof` (`Analysis/ODE/PicardLindelof.lean`) and `exists_eq_forall_mem_Icc_hasDerivWithinAt` (`ODE/ExistUnique.lean:60`), uniqueness `ODE_solution_unique` (`ExistUnique.lean:330`), Gronwall `dist_le_of_trajectories_ODE` (`ODE/Gronwall.lean:235`) | |
| analysis | differentiation under the integral `hasFDerivAt_integral_of_dominated_of_fderiv_le` (`Analysis/Calculus/ParametricIntegral.lean:225`), bump functions/mollifiers (`BumpFunction/Convolution.lean`), convolution Holder-type pointwise bound `eLpNorm_convolution_integrand_le` (`Analysis/Convolution.lean:543`); NO Young inequality for convolutions, NO Sobolev embedding, NO heat/Gaussian kernel semigroup, NO BV chain rule | |
| other | Fernique, characteristic functions of Gaussians, `integral_gaussian` (`Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean:211`); no matching polynomial / Heilmann-Lieb; no Hanson-Wright | |

## 4. Stochastic calculus in the paper: substitutes (the key question)

### 4.1 Uses
| id | L | use | substitute | cost |
|---|---|---|---|---|
| U1 | 81-90,365 | solution of eq:sde with singular drift up to lifetime; comparison process Z~ | random ODE (D2). No stochastic integral | 1.2k |
| U2 | 252-255,296 | existence/uniqueness in law of linear process with bounded field | skipped; pathwise ODE with Lipschitz field (eq:lip) and D6 | in U1 |
| U3 | 252-255, 296ff, 457-471 | Ito testing: marginals of the limit process solve the linear PDE; forward hierarchy eq:marginal; stopped Ito for Phi (L715-735) and Psi (O 153-164); backward equation for u_j (L998-1002); energy (L1028-1033) | mesh Dynkin lemmas Dyn1-Dyn3 (4.2) | 1.5-2k |
| U4 | 572-582 | Brownian maximum bound | discrete Doob + continuity (4.3) | 0.3k |
| U5 | 770-790 | Girsanov, E Lambda=A/(4 sigma), entropy of the comparison paths | discrete Girsanov + lsc of entropy (4.4) | 2-2.5k |
| U6 | 906-915 | likelihood transfer E_P e^{V-Lambda}<=e^{C/D} | Gibbs inequality `E_P V<=H(law X~(t)|rho_t^{xN})+log E e^V` + the entropy bound of U5 at time t (4.5) | 0.3k |
| U7 | 357-364 | independent exponential clock; killing by exp(-int W_N) | enlarge space by independent Exp(1); clock is a stopping time of the enlarged filtration, or Feynman-Kac weight in Dynkin | in U3 |

### 4.2 Mesh Dynkin (replaces Ito formula)
Setting: `Z_t=(X_t,V_t)` solving the random ODE with additive noise `sqrt(2 sigma) w_t`, `w` a Brownian motion of the filtration `F_t=sigma(z0,clock,frame,w_s,s<=t)` (all independent of `w`-increments by `IsPreBrownianReal.indepFun_shift` plus `iIndepFun` bookkeeping; ~400 lines).
Lemma Dyn1 (Dynkin, bounded drift): `b` adapted continuous bounded, `psi in C_c^3` (or `C^3_b`): `E psi(Z_t)=E psi(Z_0)+E int_0^t (L_b psi)(s,Z_s)ds`, `L_b psi=v.grad_x psi+b.grad_v psi+sigma Delta_v psi`.
Proof: mesh h=t/n; `psi(Z_{t_{m+1}})-psi(Z_{t_m})=grad psi.DeltaZ+1/2 D^2psi[DeltaZ,DeltaZ]+O(|DeltaZ|^3)`, `DeltaV=int b+sqrt(2 sigma)DeltaB`; `E[DeltaB|F_m]=0`, `E[DeltaB DeltaB^T|F_m]=h I`, `E|DeltaB|^4<=C h^2` (Gaussian moments, `gaussianReal`), error `sum O(h^{3/2})=O(h^{1/2})`; Riemann sums converge by continuity of `s->b_s,Z_s`.
Lemma Dyn2 (stopped form with test functions of the paper): `tau` a stopping time of `F_t` (hitting time of a closed set by a continuous adapted process; `{tau<=t}={inf_{s in Q,s<=t} dist=0}` in `F_t`; ~150 lines): `E psi(Z_{t ^ tau})=E psi(Z_0)+E int_0^{t^tau}L psi`. Proof: terms with `tau in (t_m,t_{m+1}]` contribute `E[1_{tau in (t_m,t_{m+1}]}|DeltaZ_m|]` whose sum is `<=E max_m|DeltaZ_m|`, which tends to 0 (modulus of continuity of the continuous path, dominated convergence); ~500 lines with D1.
Lemma Dyn3 (sub-Dynkin for surviving mass): for `psi>=0`: `E[psi(Z_t)1_{t<zeta}] - E[psi(Z_s)1_{s<zeta}] <= E int_s^t 1_{u<zeta} L psi(Z_u)du` (because `psi(Z_t)1_{t<zeta}<=psi(Z_{t^zeta})` for `psi>=0`). This is exactly the inequality needed for eq:marginal in the form with `nu_k>=0` dropped (L469-471, L489-492: only the sign of the loss is used). The clock enters as the weight `exp(-int W_N)` (Feynman-Kac: Lemma Dyn1 with an additional C^1 factor).
Where Phi has a singularity at r=0: apply to the process stopped at r=r* with Phi smoothly modified inside r<r*/2 (the paper itself does this, L365).
Cost: ~1.5-2k lines (Dyn1 ~700, Dyn2 ~500, Dyn3 ~300). Alternative considered: general Ito with local martingales (cost >=8k, requires stochastic integral, progressive measurability, usual conditions, continuous-time martingale convergence which Mathlib lacks).

### 4.3 Brownian maximal bound (L572-579)
`P(max_{s<=h}|B_{t+s}-B_t|>=a)<=C e^{-a^2/(Ch)}` from the discrete maximal inequality `maximal_ineq` (`Martingale/OptionalStopping.lean:145`) applied to the submartingale `exp(lambda B_{k h/2^m})` (index `ℕ` after restricting to dyadic points of the mesh), then `m->infinity` by continuity of paths (monotone limit of events). ~300 lines.

### 4.4 Discrete Girsanov and entropy of the comparison paths (L770-790)
Needed: `KL(Law(Z~_{[0,t]}) | P^{xN}) <= A(t)/(4 sigma)` with `A(t)=2 sigma E int sum|delta_i|^2`, delta bounded for fixed N.
Steps:
(Gir1) Comparison process = measurable continuous functional `Z~=Phi(z0,w~)` of `w~=w+int delta ds` (R4, pathwise uniqueness): `Phi` is continuous in the uniform topology (Gronwall with Lipschitz constant in L^1(0,T)). Under `Q` we need `law(z0,w~)=init (x) W`; `Law_Q(Z~)=P^{xN}`.
(Gir2) Freeze the drift: `delta^h_s=delta_{t_m}` on `[t_m,t_{m+1})` (F_{t_m}-measurable). Then on each step `w~^h=bridge_m + linear interpolation of (Delta w_m + h delta_{t_m})`. Facts: (i) `Delta w_m` independent of `F_{t_m}` and of the bridge `bridge_m(s)=w(t_m+s)-w(t_m)-(s/h)Delta w_m` (Gaussian, zero covariance: `IsGaussianProcess/Independence.lean:107`); (ii) a shift of `N(0,hI)` by an `F_{t_m}`-measurable bounded vector has `KL=h|delta|^2/2` (`rnDeriv_gaussianReal`, `gaussianReal_map_add_const`, compute `int log` ~150 lines). Chain rule along the steps (`klDiv_compProd_eq_add`, applied to the triangular structure; the bridge factor cancels by `klDiv_compProd_left`) gives exactly
`KL(Law_P(z0,w~^h)|init (x) W)= (h/2) sum_m E|delta_{t_m}|^2 = A^h/(4 sigma)`. Data processing `klDiv_map_le` through the continuous map `Phi` and projection to paths on [0,t].
(Gir3) Limit h->0: `delta^h->delta` in `L^2(P x ds)` (bounded, `delta` continuous in s except at the single stopping instants: dominated convergence), hence `w~^h->w~` uniformly in probability, hence `Z~^h->Z~` in probability in `C`; weak convergence of laws; `A^h->A`.
(Gir4) Lower semicontinuity of `mu->KL(mu|nu)` for weak convergence on Polish spaces (Donsker-Varadhan: `KL(mu|nu)=sup_{phi in C_b} int phi dmu - log int e^phi dnu`; easy direction via `llr_tilted_left`, hard direction via density of `C_b` in `L^1(mu+nu)` + truncation of `log d mu/d nu`; ~400 lines). Conclusion: `KL(Law_P(Z~_{[0,t]})|P^{xN})<=liminf A^h/(4 sigma)=A/(4 sigma)`.
Cost (Gir1 ~300, Gir2 ~900, Gir3 ~400, Gir4 ~400): ~2k lines. Alternatives considered and rejected:
 - TV-only lsc (portmanteau on open sets, ~150 lines) instead of KL-lsc: cheaper, but the paper needs KL on blocks (superadditivity) and at time t (U6). KL-lsc is one reusable tool; recommended.
 - General Girsanov (stochastic exponential, martingale property by bounded delta, Levy characterisation of `w~`): requires stochastic integral + Ito; >= 6k lines.
 - Direct Euler scheme comparison of the two particle systems: no control of the difference in TV; rejected.
Smooth-cutoff variants to make Gir3-Gir4 applicable to V in U6 (deviation, benign): replace `K 1_{|x|>=D}` by `K chi_D` (smooth cut-off at scale D) and `1_G` by a continuous function of the row/column sums, so that `V` is bounded continuous in the positions; all bounds of L809-905 persist (only `|chi_D K|<=|K|1_{|x|>=D/2}` and `||chi_D K-K_D||` supported on `D/2<=|x|<=D` enter, and the bias bound `||K_D*rho-E||_inf<~D^{d0-2}` is unchanged).

### 4.5 Likelihood transfer (L906-915)
`E_P V(X~(t)) <= KL(Law_P(X~(t))|rho_t^{xN}) + log E_{rho_t^{xN}} e^V` (easy direction of DV, `llr_tilted_left`), `KL(Law_P X~(t)|.)<=A(t)/(4 sigma)` by data processing from Gir4. Then Jensen with eq:thin. Gives `E_P|Y|^2<~A(t)+D^-1+E m` verbatim.

### 4.6 What each substitute costs against the general tool
| tool | general (in the project) | substitute |
|---|---|---|
| Brownian motion existence | 1.5-3k (Levy-Ciesielski or Kolmogorov-Chentsov) | none (hypothesis, D4); optional 1.5k |
| stochastic integral + Ito formula | >= 6k (progressive measurability, L^2 isometry, localisation) | mesh Dynkin 1.5-2k |
| Girsanov + Novikov/Levy characterisation | >= 6k | discrete Girsanov + KL-lsc 2k |
| continuous-time Doob, hitting times | 1-2k | 0.45k |
Total: ~12-20k against ~5-6k. Recommendation: build the substitutes; do NOT build general stochastic calculus. Risk: Dyn2/Dyn3 (stopped Dynkin) and the independence bookkeeping on the enlarged filtration are the longest items.

### 4.7 Not stochastic but similar in kind
(i) BV-in-time chain rule for the p-th power (L493-512) replaced by a discrete-in-time inequality: for a function `G` nonincreasing plus absolutely continuous, `d(g^p)<=p g^{p-1}dg` for `g>=0`; elementary real analysis, ~250 lines. (ii) Mollification of eq:marginal needs only the weak form for `psi>=0` provided by Dyn3 (no density regularity needed): `g_k^delta=g_k*phi_delta` satisfies `(d/dt)g_k^delta<=F^delta` in `D'(0,T)` pointwise in `z`.

## 5. Reuse from Part A
Part A is a separate Lean package; recommendation: COPY needed files into `VPFPChaos/Infra/` (generalised where noted), no cross-package dependency (Lake `require` of a 200k-line library would slow builds and couple versions). All are generic in the measurable space unless stated.
| item | Part A file:line | use in Part C | action |
|---|---|---|---|
| Pinsker `tvDist_le_sqrt_klDiv` | `Infra/Probability/Pinsker.lean:114` (via `binary_pinsker:80`, `set_klFun_le:91`) | C5, F1 (TV<=sqrt(2H)) | copy verbatim (any `α`) |
| block superadditivity `klDiv_marginal_blocks_le:261`, `klDiv_marginal_mul_le:302` (exchangeable, `n*k<=N`) | `Infra/Probability/Superadditivity.lean` | C5 with `α := CemPath T` (needs `Measure (Fin N -> α)` and Polish not required) | copy verbatim |
| conditioning + superadditivity + Pinsker `tv_of_conditioned` | `Long/S1Intro/VacuumAux.lean:146` (typed to `Phase`, `Config N`) | not needed (Part C has no conditioning step); template for typing | generalise if used for L1.5 / C5 |
| exchangeability of the law (`pi_map_perm:158`, `law_exchangeable:178`) | `Infra/Probability/Entropy.lean` | symmetry of `P_N`, `W` permutation invariance | adapt: for the random ODE use uniqueness (R1) instead of Lipschitz flow |
| Schur test `eLpNorm_integral_operator_le_of_schur` (L^2), `lintegral_sq_schur_le:92`, `lintegral_weighted_cs:34` | `Infra/Potential/Schur.lean` | C4 (columns deleted, `||M||_op<=C_A`) in L^2; the L^p Schur/Young is NEW | copy L^2 versions |
| Holder/Chernoff/Bernstein (`bernstein_chernoff_sum:157`, `bernstein_mgf_le_of_centred:114`, `exp_le_one_add_add_two_mul_sq`), `measure_ge_le_eLpNorm_div`, Hoeffding `hoeffding_sum` | `Infra/Probability/Bernstein.lean`, `MomentTail.lean:22`, `Infra/Fluct/Hoeffding.lean:36` | S1 (eq:iid), E2 Markov step | copy |
| kernel bounds: `coulombKernel` (`Setting/Kernel.lean:17`), `norm_coulombKernel_eq:95`, `integrableOn_coulombKernel_ball:105`, `integral_norm_coulombKernel_ball:115`, `integral_rpow_norm_ball:51`, `norm_kernelConv_le:92` (sup bound), `kernelConv_logLipschitz:178`, `norm_coulombKernel_sub_le:31` | `Infra/Potential/LocalIntegrability.lean`, `SupBound.lean`, `LogLipschitz.lean` | L1 (K in L^{p'}_loc), L4 (eq:lip needs a W^{1,p}-version, not log-Lipschitz) | copy; `Pos := EuclideanSpace R (Fin 3)` is the same type |
| Picard/global solution pattern `IsSolOn`, `exists_local_solution`, `IsSolOn.glue`, `IsSolOn.eq_of_lt` | `Infra/Flow/GlobalSolution.lean:33-198` | R1 | adapt to time-dependent field `(X,Y)'=...` with continuous noise path |
| Liouville/phase-volume preservation (`Infra/Flow/Liouville.lean`) | | R3 (additive-noise flow preserves volume pathwise: `Y=V-sqrt(2 sigma)w` shear) | read; statement differs |
| `klDiv_withDensity_eq_integral_log` | `Infra/Probability/Entropy.lean:35` | Gir2 (explicit densities) | copy |
| Gaussian process / convergence in law in `C` (`convergence_in_law_C:74`), tightness (`Infra/Fluct/Tightness.lean`) | `Infra/Fluct/GaussianProcess.lean` | possibly Gir3 (weak convergence of laws on `C`) | check |
| disjoint-tuples/GLZ `glz_decoupled_moment` (`Infra/Probability/GLZ.lean:34`), `disjoint_lemma` (`Long/S2Law/Disjoint.lean:70`) | | NOT used: Part C replaces decoupling by matching polynomial + Gaussian comparison (C4) | none |
| `likelihood transfer` of Part A (`tv_of_likelihood`, `Vacuum.lean:421`) | | Part C needs the exponential-moment transfer of Gir4/4.5, different | none |
Everything stochastic (U1-U7) is new; also new: the PDE of section 1.4 (Gaussian kinetic kernel, Duhamel in `B`), the hierarchy, the angular lemma, Heilmann-Lieb, Hanson-Wright-type comparison.

## 6. Dependency graph, layout, order, sizes
Graph (arrows = depends on):
```
Setting/{Basic,Kernel,Data} -> Statement (defs D2-D8) -> Main
Infra/ODE(R1) -> Infra/Dynkin(Dyn1-Dyn3) -> Infra/Girsanov(Gir1-Gir4) -> Paths/*
Infra/Prob (Pinsker, superadditivity, DV, Doob, matching, Gaussian comparison) -> Paths/*, Final/*
Limit/* (L1-L5) -> Paths/Comparison (E_t, eq:lip), Final/Forward(F2)
Hier/{Stops,Frame,Equation} -> Hier/Weights(P1) -> Stops/{Dual,Exits,Angular,FirstApproach} -> Paths/{Close,Centred,End} -> Final/{Entropy,Forward,Repulsive} -> Main
Occupation/* (optional) -> Paths/End' 
```
Module layout (`lakefile.toml`: package `vpfp_chaos`, `[[lean_lib]] name="VPFPChaos"`, Mathlib `v4.37.0`, same options as Part A; `module` files, `public import`, namespace `VPFPChaos`):
| dir | modules | sizes (lines) |
|---|---|---|
| `Setting/` | `Basic` (Pos, Phase, Config, O), `Kernel` (Coulomb, periodic datum), `Data` (DataClass), `Solution` (D2 solution, lifetime), `Laws` (CemPath, pathMap, lawN, marginals, TV), `PDE` (IsProbSolution, IsForwardSol), `Statement` | 1.8k |
| `Infra/ODE/` | `RandomODE` (local existence, uniqueness, continuation), `Lifetime` (exhaustion), `ContDep` (Gronwall), `Measurability` | 2.0k |
| `Infra/Prob/` | `Pinsker`, `Superadditivity`, `Gibbs`, `DV` (Donsker-Varadhan + lsc), `Doob` (dyadic max bound), `GaussianMoments`, `Chernoff`, `Matching` (Heilmann-Lieb Z(s)), `GaussComparison` (E e^{q|Meps|^2}), `Schur`, `Exchangeable` | 4.5k |
| `Infra/Dynkin/` | `Filtration` (indep. of increments), `StoppingTimes`, `MeshDynkin` (Dyn1), `Stopped` (Dyn2), `SubDynkin` (Dyn3) | 2.2k |
| `Infra/Girsanov/` | `GaussianShift`, `Triangular`, `Bridge` (Gir2), `FrozenDrift`, `Limit` (Gir3), `Lsc` in `Infra/Prob/DV` (Gir4) | 2.3k |
| `Infra/Analysis/` | `KernelBounds` (K in L^q_loc, potential), `Young`, `Mollifier`, `BVChain`, `GaussianKernel` (Gamma_t estimates), `Duhamel` | 3.5k |
| `Limit/` | `Norms` (B), `FreeSemigroup` (L1), `Contraction`, `Identification` (L2), `Derivatives` (L3, L4), `Smoothness` (L5), `FW` (L6, optional), `McKeanVlasov` (R4, D6, P) | 9.0k |
| `Hier/` | `Scales` (S1), `Stops` (S2), `Frame` (S3), `Equation` (eq:marginal via Dyn3), `Weights` (P1), `Integrated` (justification) | 8.5k |
| `Stops/` | `Dual` (E1), `Mesh`, `QExit` (E2), `MatchExit` (E3), `ClockExit` (E4), `SpeedExit` (E5), `Angular` (A1, 4k), `FirstApproach` (A2), `Repulsive` (A3) | 10.5k |
| `Paths/` | `Comparison` (C1, R4), `Labels` (C2), `Inner` (C3), `Centred` (C4: Schur, partition, GaussComparison, Matching), `End` (C5), `Claim` (eq:claim) | 8.0k |
| `Final/` | `Transfer` (F1), `Entropy`, `Forward` (F2), `Kernel` (F3), `Repulsive` (F4), `Main` | 6.0k |
| `Occupation/` | O1-O3 | 4.0k |
Total: 1.8+2.0+4.5+2.2+2.3+3.5+9.0+8.5+10.5+8.0+6.0+4.0 = 62.3k lines with Occupation, 58.3k without. Haiku-line equivalent: ~600 provable lemmas of 50-150 lines.
Order (each step has its audited gate):
| step | content | lines | notes |
|---|---|---|---|
| G0 | `Setting/*` statements, no sorry in definitions; `Statement` compiles; sanity lemmas (e.g. `lawN` is a probability measure for probabilistic `W`) | 1.8k | auditor reviews faithfulness (D1-D10) first |
| G1 | `Infra/ODE` + measurability of `pathMap` | 2.0k | enables everything |
| G2 | `Infra/Prob` (Pinsker, superadditivity: copy; Gibbs, DV, Doob, GaussianMoments) | 3k | independent of G1; parallel |
| G3 | `Infra/Dynkin` | 2.2k | after G1 |
| G4 | `Infra/Girsanov` | 2.3k | after G1,G2,G3 |
| G5 | `Limit/` L1-L4 (L5, L6 optional) | 7k | pure analysis; parallel to G3-G4 |
| G6 | `Hier/` through P1 | 8.5k | after G3, G5 |
| G7 | `Stops/` E1-E5, A1-A3 | 10.5k | A1 (angular) can start at G0 (calculus only) |
| G8 | `Paths/` C1-C5 -> eq:claim (milestone M1: iid theorem) | 8k | needs G4, G6, G7 |
| G9 | `Final/` F1 -> entropy case (M2) | 1.5k | |
| G10 | F2-F4 forward equation (M3) | 4.5k | high risk |
| G11 | Occupation note (M4) | 4k | after A1 |
Number of statements: about 55 numbered items in section 1 expand to roughly 450-600 lemmas.
Parallel assignment suggestion: Haiku 1 = G2+G4 (probability), Haiku 2 = G5 (analysis), Haiku 3 = G7 `Angular` + G1; auditor reviews statements before proofs start.

## 7. Paper issues (checked unless stated)
Verified by exact arithmetic (python fractions, p=256): d0=765/256; matching exit exponent 3+3/p-(13/20)(2d0-1)=-571/2560<-1/5; at-zero exponent -453/512; clock exponent -1477/5120<=-1/4; balance N^2 b^{d0-1}=b^{d0-4}=N^{2/3+2/p}=N^{259/384}<=N^{17/25}; N^{1+1/p}D^{2(d0-2)}=N^{269/1024}<=N^{2/3+2/p}; D^-1=N^{3/8}; angular exponent 7p'/8+4/(p-1)=76/85<1; occupation exponents 244/255 and 260/255-1/16=781/816<1; D^2<=R<D (13/20 in (3/8,3/4)); N^2 d^2=1/L; |U|<~N^-2 loss exponent 1/(p-1)-2(1-2p'/3)=-503/765<0; pairs-at-D^2 discard N^2(D^2)^3=N^{-1/4}; 17/25 gives 1-17/25=8/25. Also checked by hand: generator eq:generator and cancellation eq:cancel (Gaussian identity (d_ll+l^-1 d_l)phi=4 d_Theta phi, `partial_r Theta=8 sigma r^2/s` for `s>=2r^gamma`); entropy inequality eq:transfer (e^{aW}<=1+(e^a-1)W, choice e^a-1=1/w gives log 2); E Lambda=A/(4 sigma); Y_k comparison argument; Hanson-Wright step (det(1-2q M*M)^{-1/2}<=e^{2q||M||_HS^2} when 2q||M||^2<=1/2, `-log(1-x)<=2x`); Heilmann-Lieb derivative formula (log Z)'=sum w_e P_s(both ends free); conditional-expectation identity Y=16 E_*[M1|C]; TV normalisation (sup_{|psi|<=1} equals Mathlib `tvDist`; Pinsker `TV<=sqrt(2H)`); inequality `|M_ij|` second moment sum `<=C/D` from `||K_D||_2^2=1/D`, density of a difference bounded by `||rho||_2^2`. I found no error in these steps.
Not re-derived (only read): Prop weights justification in integrated form (L493-512); derivative bounds of Phi (L655-693) beyond the two identities above; sections L225-323 (limit equation: contraction constants, regularity, Remark FW) beyond exponent checks; the backward-equation argument L985-1016; the occupation note estimates O 98-165 beyond exponents.
Statement ambiguities and imprecisions (to be fixed in the Lean statement; none refutes the theorem):
 I1. L93-96 "probability solutions are narrowly continuous distributional solutions": the product `E_t f_t` with `E_t=K*rho_t` needs `f_t` to be a function, or the field to be defined `f_t`-a.e.; the TV argument (L263-264) uses finite measures. Resolved by D7. "Bounded field = bounded Borel representative of the drift": the representative must equal `K*rho_t` `f_t`-a.e. at a.e. t; state it.
 I2. L136-139 "probability solution of the forward equation ... even if only imposed on O": it is not said whether `nu_t` is a probability on Omega^N or on O, nor how the `k`-marginal `nu_t^(k)` is defined when `nu_t` charges `O^c`; L984-985 produces only a subprobability on `O`. Resolved by D8 (probability on Omega^N, equation tested on C_c^inf(O)); then `nu_t^(k)` is the ordinary marginal. In the proof (L1017-1025) the excess mass of `nu_t^(k)` over the projection must be nonnegative on all of Omega^k: follows from eq:dominate for the k-marginal.
 I3. L99-101: `P` is "the law of one particle with force `E_t(X)`" for a bounded Borel field; uniqueness in law uses Girsanov (L252-253). The comparison proof uses pathwise uniqueness (L764-768), needing the continuous representative: use D6.
 I4. L596-605: the weight `hat w=omega(x_1)e^{lambda(|v_1|^2+|v_2|^2-a/r)}` is written for attraction; for repulsion the exponent is `+a/r`. The lemma (with the attractive weight) implies the repulsive case because `||.||_*` is monotone in the weight and `hat w<~w_2` still holds; state this once.
 I5. L111-119: "computable from the proof" is not formalisable; the Lean statement uses existence of `T,C` uniform over the data class (D9). The same `T,C` serve both signs (not stated explicitly).
 I6. L535-537 (eq:dual) uses `h` of the first `k` primed labels, while `Q_i, matching` events are defined with original labels; the paper says "take `i` as origin" (L552): requires the symmetry statement `L375-377` for relabelling `1<->i` together with the stop rule; explicit lemma needed (inventory S3).
 I7. L494-512 justification in integrated form restricts initial positions "to a large ball without renormalising" and then removes the ball "by monotone convergence for Y_k"; the bounds for `J_{i,k}` are "applied again for the signed fluxes" (L520-521): the passage needs `J` for the unrestricted system; two-line argument missing but routine.
 I8. L313-323 (Remark FW): the step `int|E[h-q]|j<~m_R(1+m_R)` uses `||j||_1<~1+m_R` (not stated; true since `j<=int(1+|v|^10)q`), only `||j||_inf<~R^12` is stated.
 I9. L1026-1033 (repulsion): `E H_N(0)<infinity` is not needed since the argument starts from deterministic points (paper does this); but the Lean statement F4 must be stated for every start point in `O`.
Formalisation-motivated changes (declared deviations, all weaker or equal): D1 (torus kernel hypothesis), D4 (Wiener measure hypothesis), D6 (continuous representative), D7 (measure-valued solutions), smooth cut-offs in 4.4 (replace `K1_{|x|>=D}` and `1_G`), optional omission of L6 (FW remark) because uniqueness is proved in the class of L2.
