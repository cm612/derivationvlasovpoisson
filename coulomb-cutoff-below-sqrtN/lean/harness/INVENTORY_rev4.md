# INVENTORY of Coulomb-cutoff-rev4.tex (short version, "rev4")

Source: /home/claude/derivationvlasovpoisson/coulomb-cutoff-below-sqrtN/Coulomb-cutoff-rev4.tex (903 lines). Line numbers `Lnnn` refer to this file.
Printed numbers: theorem, proposition, lemma and remarks share ONE counter (`\newtheorem{...}[theorem]`); equations are numbered `section.n` and only labelled `equation` environments are numbered (`equation*` are not). Printed equation numbers below are my reconstruction (not compiled).

## 0. Metadata
- Title: "Mean-field derivation of the three-dimensional Vlasov-Poisson system with cutoff below $N^{-1/2}$" (L42). No `\author`, no acknowledgements, no funding, no arXiv id. Header comment (L1-4): "v4 AI, 13 Dec 2026. Short independent version of Coulomb-cutoff-rev3. One fixed cutoff. Work directly with the physical velocities, using two averaging times. The stronger estimates are recorded in remarks. No attribution or funding data added."
- Abstract (L47-56): derivation of 3D VP for repulsive/attractive Coulomb force with cutoff at $N^{-51/100}$; estimates $\log(F_N/f^{\otimes N})$ on any finite time interval; gives propagation of chaos in TV and control of close encounters.
- Bibliography: 20 items (BP, BH, BDJ, CJPW, DJeq, DJ, FHP, GLZ, Grass, HJ, HJ2, JW, JW2, LP, Rev3). Rev3 = "Many-particle project, ... third revision, unpublished manuscript (12 December 2026)".

## 1. Sections
1 Introduction (subsections, unlabelled: 1.1 Close encounters; 1.2 The equations; 1.3 Initial data; 1.4 Propagation of chaos; 1.5 Previous results; 1.6 Ideas of the proof)
2 The logarithm along the flow `sec:log` (2.1 Cancellation of the linear terms; 2.2 From independent points to interacting particles)
3 Estimates for independent points `sec:product` (3.1 Estimates on sums; 3.2 Omitting a few labels; 3.3 The force error)
4 Averaging along pairs of characteristics `sec:average` (4.1 A primitive for the force term; 4.2 Choosing the time; 4.3 Cost of changing the time; 4.4 One partner or two)
5 Trajectories, encounters and fluctuations `sec:consequences`

## 2. Conventions and notation
- $K(x)=\omega x/|x|^3$ on $\R^3$, $\omega=+1$ repulsive, $-1$ gravitational. $\eps:=N^{-51/100}$, $K_\eps(x)=\omega x/\max(|x|,\eps)^3$ (continuous, Lipschitz with constant $O(\eps^{-3})$, odd). $N\eps^2=N^{-1/50}\le1$ is used.
- Particle system (eq:particles, 1.1): $\dot X_i=V_i$, $\dot V_i=F_i(Z)=\frac1N\sum_{j\ne i}K_\eps(X_i-X_j)$.
- Vlasov (eq:vp, 1.2): $\partial_tf+v\cdot\nabla_xf+E_t\cdot\nabla_vf=0$, $E_t=K*\rho_t$, $\rho_t=\int f_tdv$ (uncut kernel). $\phi_{t,s}$ = characteristics from time $s$ to $t$ of this equation. $f_t(z)=f(t,x,v)$, "$t\ge0$" (L124) but later also negative times.
- $F_N(t)$ joint density of particles, $F_N^{(k)}$ first $k$-marginal, $\mu_t(dz)=f_t(z)dz$.
- $\lambda(t)=\log\frac{F_N(t,Z(t))}{f_t^{\otimes N}(Z(t))}$; $p:=N^{7/50}$.
- $\psi_t:=\nabla_v\log f_t$; $\DF_i:=F_i-E_t(x_i)$; $h^Q_t(z,z')=(\psi_t(z)-\psi_t(z'))\cdot Q(x-x')$; $\Pi_j$ integrates $j$-th variable against $\mu_t$; $U^Q_t=(1-\Pi_1)(1-\Pi_2)h^Q_t$; $\mathcal R(t,Z)=-\frac1N\sum_{i<j}U^{K_\eps}_t(z_i,z_j)$; $\D_N$ = derivative along particle flow incl. $\partial_t$.
- "With parameter $A$": exception probability $\le e^{-Ap}$, fixed $A\ge1$, $N$ large (L379-385). $a\pc b$: $\le$ up to constant and fixed power of $\log N$, constants may depend on $A$. $\lesssim$: up to constants depending on $T$ and bounds in (eq:data). Row norm: in either variable uniformly in the other; $\|\cdot\|_{{\rm row},q}$ row $L^q(\mu)$ norm.
- $M:=(N\eps^2)^{-1}=N^{0.02}$; $C_{ik}:=\frac1NK_\eps(x_i-x_k)-\frac1{N-1}E_t(x_i)$, so $\DF_i=\sum_{k\ne i}C_{ik}$.
- $\tau=N^{-2/15}$, $m=N^{-1/3}$, $D_0=N^{1/200}$, $r_0=(N\tau)^{-1/2}$, $b$ = splitting radii ($N^{-1/4}$ in 3.3, $N^{-0.36}$ in 4.3). $\chi$ smooth non-increasing, $=1$ on $[0,1]$, $0$ on $[2,\infty)$; $K^\tau=\chi(|\cdot|/\tau)K_\eps$.
- $P^l,B^l,g^l$ ($l=m,\tau$), $I,H,w_i,P,\Gamma,\calG,k_a$: defined in Section 4 (see items below).
- $\mathcal Z_N(s)=N^{-1/2}\sum_i(\delta_{Z_i(s)}-\mu_s)$ (Remark 7).

## 3. Definitions
There is NO `definition` environment. All definitions are in-text; the notation list in §2 is the complete set (about 30 symbols). Implicit points: (i) $f_{in}$ "positive $C^2$ probability density" with (eq:data) (see D1); (ii) $F_N(t)$ is taken as the density of the pushforward by the particle flow (exists because the flow is Lipschitz and volume preserving), never defined explicitly; (iii) $\|\cdot\|_{\rm op}$ in (eq:glz) is the operator norm on $L^2(\mu)$ (L404), with $\|H\|_2=\|H\|_{L^2(\mu\otimes\mu)}$ unstated normalisation relative to $N$; (iv) $\lesssim$ constants "depend only on $T$ and the bounds in (eq:data)" (L160) -- which quantities exactly (c, $\int e^{c|v|}f_{in}$, $\|\nabla\log f_{in}\|_\infty$, $\|\nabla^2\log f_{in}\|_\infty$) is not specified; (v) the particle flow/density $F_N(t,Z)$ and "$\mu_t^{\otimes N}$-mass" of exceptional sets are defined on $(\R^6)^N$.
- D1 (L128-133, eq:data = (1.3)): $f_{in}>0$, $C^2$, $\int f_{in}=1$, exists $c>0$ with $\int_{\R^6}e^{c|v|}f_{in}<\infty$ and $\nabla\log f_{in},\nabla^2\log f_{in}\in L^\infty$. Example $C\exp(-\sqrt{1+|z|^2})$.

## 4. Statements (numbered environments)

### Theorem 1 `theo:main` (L145-163) -- Main theorem
Hypotheses: $f_{in}$ as D1; initial points of (eq:particles) i.i.d. density $f_{in}$; "let $f$ solve (eq:vp) with the same initial datum" (NO regularity/uniqueness/class stated in the statement; classical solution on $[-1,T+1]$ with (eq:bounds) is assumed in the text of 2.1, L273, and L161-162 "given the classical solution bounds (eq:bounds)"); either sign $\omega$; any $T>0$, any $D>0$.
Conclusion: with probability $\ge1-C_DN^{-D}$: (eq:log, 1.4) $\sup_{0\le t\le T}|\lambda(t)|\le CN^{7/50}$; and (eq:tv, 1.5) for all $1\le k\le N$: $\sup_{t\le T}\|F_N^{(k)}(t)-f_t^{\otimes k}\|_{TV}\le C\sqrt kN^{-43/100}$. $C$ depends on $T$ and (eq:data) bounds; $C_D$ also on $D$.
Note: eq:tv is deterministic (not a probability statement); eq:log is per-realisation.
Uses: (eq:bounds) [R4.2.1], Prop 3, (eq:transfer), (eq:centred), (eq:score), Pinsker, superadditivity of relative entropy.
Proof (L342-375), steps:
 1. (eq:transfer) $\PP(Z(t)\in S,\lambda(t)\le Bp)\le e^{Bp}\mu_t^{\otimes N}(S)$, deterministic $t$ [one line; follows from $F_N\le e^{\lambda}f^{\otimes N}$ -- asserted without proof].
 2. Fix $B\ge1$, deterministic start time $s$ with $\lambda(s)\le Bp$; stop when $\lambda$ reaches $2Bp$; apply (eq:fixed) with $A=3B$; failure probability at time $t$ before stop $\le e^{-Bp}$ (this uses (eq:transfer) with $2B$ in place of $B$).
 3. Fubini+Markov: exceptional times of total length $\le e^{-Bp/2}$ except with prob $O_T(e^{-Bp/2})$ [no detail].
 4. Whp initial velocities $\le N$, hence all velocities $\le N^2$ (accelerations $O(\eps^{-2})$) [prob $1-O_D(N^{-D})$ asserted without argument; needs exponential moment]. Exceptional times cost $o(1)$ in the integral.
 5. Mesh argument on a polynomial mesh starting at $s$, interpolation from the preceding mesh point, to get $\sup|P|=o(p)$ up to stopping [uses "derivative of $P$ bounded by power of $N$ for $|V|\le N^2$" in Prop 3].
 6. Integrate (eq:centred): $|\lambda(t)-\lambda(s)|\le o(p)+3CBp(t-s)$; the stop is excluded for $t-s\le1/(6C)$; start with $B=1$ and double $B$ at each step; gives eq:log on $[0,T]$ [finitely many steps; union of exceptional events; no detail on probabilities of the iteration].
 7. $|\dot\lambda|\lesssim N\eps^{-2}$ deterministically $\Rightarrow\Ent(F_N(t)|f_t^{\otimes N})=\EE\lambda(t)\lesssim p$ [asserted "we deduce"; needs eq:log and bad set of probability $N^{-D}$].
 8. Superadditivity of relative entropy on $\lfloor N/k\rfloor$ disjoint blocks, symmetry (exchangeability of $F_N$), Pinsker: eq:tv. Arithmetic: $\sqrt{kp/N}=\sqrt kN^{-43/100}$ [checked].

### Proposition 3 `prop:fixed` (L327-340) -- Fixed-time estimate
Hypotheses: $\psi_t$, $-1\le t\le T+1$, continuous family of vector fields with uniformly bounded $C_b^1$ norms; $\mathcal R$ formed as in (eq:centred) with these fields (centring against $\mu_t$, the Vlasov solution); $p=N^{7/50}$.
Conclusion: there is a locally Lipschitz $P(t,Z)$ such that for any fixed $A\ge1$, uniformly in $t\in[0,T]$, outside a set of $\mu_t^{\otimes N}$-mass $\le e^{-Ap}$: (eq:fixed, 2.4) $|P|=o(p)$ and $|\mathcal R-\D_NP|\le CAp$. $C$ independent of $A$, $N$ large depending on $A$. Along paths with $\max_i|V_i|\le N^2$, the derivative of $P$ is bounded by a fixed power of $N$.
Uses: Sections 3 and 4 entirely, (eq:bounds), Lemma 4, (eq:glz), (eq:disjoint), (eq:force).
Proof: Section 4, structured as: (a) primitives $P^\tau,P^m$ and identity (eq:translation); (b) caps (eq:caps), rows (eq:rows); (c) GLZ on $NP^\tau/\tau$, $NB^\tau$, $U^{K_\eps-K^\tau}$: (eq:pairs); (d) weights $w_i$, $P$ (eq:weights), good set $\calG$ (eq:good); (e) cost of changing time, derivative of weights; (f) long derivative sum (eq:last) via one-partner and two-partner analysis; (g) assembly L739-746. See R4.4.* items for each step. Many steps are asserted with "Indeed ..." sketches.

### Lemma 4 `lem:omit` (L430-461) -- Omitting a few labels
Hypotheses: $0\le H\le1$ symmetric, $N\sup_z\int H(z,z')d\mu(z')\pc1$, $D_0=N^{1/200}$.
Conclusion: with parameter $A$ there is $\calG$ omitting all but $O(p)$ labels with $\max_i\sum_{j\in\calG}H_{ij}\le D_0$ (all $i$) and $\max_{i\in\calG}\sum_jH_{ij}\le D_0$ (diagonal omitted).
Proof outline: (1) dyadic levels $N^{-3}\le u\le1$: remove groups of $k(u)=\lceil\sqrt{D_0}/u\rceil$ remaining neighbours of any sampled centre having $H_{ij}\ge u$, until impossible. (2) For $l$ disjoint groups at levels $u_a$: union bound $N^{O(l)}\prod_a(eN\pi_a/k_a)^{k_a}$, $\pi_a=\min(1,C\log^CN/(Nu_a))$ [sketched "Indeed choose the centres and the groups, condition on centres; at most $l$ neighbours are themselves centres, costing $N^{O(l)}$"]. (3) Bases $\le D_0^{-1/3}$ for large $N$ [asserted]. (4) $k_a\ge\sqrt{D_0}$, summation over lengths and levels with $\sum_ak_a\ge p$ costs $\le e^{-cp\log N}$ [asserted]. (5) Remaining rows are $O(\sqrt{D_0}\log N)$; by symmetry the omitted points contribute $O(p\sqrt{D_0}\log N)$ to remaining rows; also omit centres with full sum $>D_0$ [asserted].
Note: used "only once" (L428), in Section 4.2 for $H$ and $\Gamma$ (with $H\le2$ and $\Gamma/(C\log^CN\,\tau^3M)$ normalised).

### Remark 2 "Other cutoffs and data" (L174-188)
Literature/discussion only. Makes claims about the long version [Rev3] (cutoff $N^{-\beta}$ up to $\beta=67/120$ on finite intervals, $14/25$ for short times; odd regularisations; polynomial velocity tails; data with vacuum, Gaussians, $\exp(-1/(1-|z|^2))$; maximal error over all particles and times $\le C_D(N\eps)^{-1/2}$ w.p. $1-O_D(N^{-D})$; sharper marginal rates; perturbations of the product law). No proof here; nothing used later. Not to be formalised beyond a comment.

### Remark 5 "Trajectories" (L755-766)
Claim with a short proof (compressed). Statement: with $\bar Z_i(t)=\phi_{t,0}(Z_i(0))$: $\EE\sum_i|\DF_i|^2\lesssim1/\eps$ and $\EE\sup_{t\le T}|Z_1(t)-\bar Z_1(t)|^2\lesssim_T\int_0^T\EE|\DF_1|^2dt\lesssim_T1/(N\eps)$; "Coupling equal labels gives propagation of chaos on path space" (no formal statement).
Proof steps: (1) (eq:force) with all labels at fixed $t$ + deterministic bound on the exceptional set [requires transfer (eq:transfer)/(eq:log) to interacting particles; stated as "The estimates for independent points can now be used at positive times by (eq:log) and (eq:transfer), taking $A$ large" L750]; (2) exchangeability; (3) Gronwall with Lipschitz $E_t$ [uses $\dot V_1-\dot{\bar V}_1=\DF_1+(E_t(X_1)-E_t(\bar X_1))$]. Path-space chaos: only asserted.

### Remark 6 "How often does a particle enter the cutoff region?" (L768-794)
Claim with a concise proof, plus a cited (not proved) limit. Statements: (a) for $\eps\le r\le1$, $\PP(A_r)\lesssim_TNr^2$ for the interacting system; (b) $\PP(A_{r_N})\to0$ if $r_N=o(N^{-1/2})$; (c) at the cutoff $\PP(A_\eps)=O_T(N^{-1/50})$; (d) $C_I/(N^2\eps^2)\to\frac\pi2\int_I\int_{\R^9}|v-w|f_tf_t\,dxdvdwdt$ in probability, for $I\subset[0,T]$ "sufficiently short" -- CITED from [Rev3, Section 6], not proved.
Proof of (a): $H_{ij}=(1+|v_i|+|v_j|)\mathbf 1_{|x_i-x_j|\le2r}$; under product law $\EE\sum H\lesssim N^2r^3$ by (eq:bounds); parameter $A$: velocities $O_A(p)$, each particle has $O_A(Nr^3+p)$ neighbours by Bernstein; $p^3=o(N^2\eps^3)$ and (eq:disjoint) give $\sum_{i<j}H_{ij}\lesssim_AN^2r^3$; transfer to actual particles via Cauchy-Schwarz and $|V_i(t)|\le|V_i(0)|+C_T\eps^{-2}$ on the exception; a visiting pair contributes $\ge1$ to $H_{ij}(0)+r^{-1}\int_0^TH_{ij}dt$ ("by traversal of the annulus", asserted) [requires the near-rectilinear motion estimate; only sketched]. (b),(c) by monotonicity and $N\eps^2=N^{-1/50}$ [checked].

### Remark 7 "Fluctuations" (L796-831)
Claim with a SKETCH only ("Let us sketch the proof"). Statement: for $t\in[0,T]$, $\varphi\in C_c^\infty(\R^6)$, let $b$ solve adjoint linearised equation $(\partial_s+v\cdot\nabla_x+E_s\cdot\nabla_v)b_s=-\int K(y-x)\cdot\nabla_wb_s(y,w)f_s(y,w)dydw$ with $b_t=\varphi$. Then $\langle\mathcal Z_N(t),\varphi\rangle$ converges jointly (finitely many $\varphi$) to a centred Gaussian family with covariance $\mathrm{Cov}_{\mu_0}(b_0,b_0')$.
Sketch: (1) $b_s\in C_b^2$ on $[-1,T+1]$ by iteration along characteristics and Poisson estimates (integrate by parts in $w$); (2) take $\psi_s=\nabla_vb_s$; $\sqrt N\frac{d}{ds}\langle\mathcal Z_N,b_s\rangle=\frac12\iint h^{K_\eps}_s\mathcal Z_N\mathcal Z_N+O(N\eps^2)$; (3) quadratic term $=-\mathcal R+O(1)$ [asserted]; (4) Prop 3 + (eq:transfer): $\langle\mathcal Z_N(t),\varphi\rangle=\langle\mathcal Z_N(0),b_0\rangle+O_{\PP}(p/\sqrt N)$; (5) $p=o(\sqrt N)$ and the ordinary CLT. Convergence in $C([0,T],H^{-r})$, $r>3$: only cited [Rev3, Section 7].

## 5. Unnumbered claims on which proofs rely (identifier R4.<sec>.<n>, label)
Kind: [D] derived/proved with argument (even if compressed), [S] sketched ("Indeed ..." only), [A] asserted, [C] cited, [Def] definition.

### Section 1
- R4.1.1 (dichotomy display L75-81, no label) $\PP(A_{r_N})\to1$ if $\sqrt Nr_N\to\infty$, $\to0$ if $\sqrt Nr_N\to0$, for $N$ independent Vlasov characteristics, tagged first particle, $A_r$=some other particle within $r$ of the tagged at some $t\in[0,T]$. Motivational (not used later). [S] L82-97.
- R4.1.2 (L84-86) $\PP(A_r|z)=1-(1-q_r(z))^{N-1}$, $q_r(z)\asymp_{z,T}r^2$. [S] upper bound via annulus crossing and (eq:bounds); lower bound via visits with partner velocity near $v+2e_1$, tests spaced $3r$ apart, probability $\ge c_zr^3$ "by positivity" (needs $f>0$).
- R4.1.3 `eq:particles` (1.1) system. [Def]
- R4.1.4 `eq:vp` (1.2) Vlasov. [Def]
- R4.1.5 `eq:data` (1.3) assumption on $f_{in}$. [Def/hyp]
- R4.1.6 `eq:log` (1.4) main estimate on $\lambda$ (Theorem 1). R4.1.7 `eq:tv` (1.5) TV bound (Theorem 1).
- R4.1.8 (L168-172) "At any time it transfers to the actual particles estimates for independent points whose exceptional probability is small compared with $\exp(-CN^{7/50})$." [Meta-statement implementing eq:transfer; proved as part of Thm 1 proof only for event $\lambda\le Bp$.]
- R4.1.9 diagram (L238-261): informal summary (fixed-time estimate $|P|=o(p)$, $|\dot\lambda-\dot P|\le CAp$ outside mass $e^{-Ap}$) -- same as Prop 3.

### Section 2
- R4.2.1 `eq:bounds` (2.1) For the classical solution on $[-1,T+1]$ and some $c'>0$: $f_t(x,v)\lesssim e^{-c'|v|}$, $\|\nabla\log f_t\|_{C_b^1}+\|E_t\|_{C_b^2}\lesssim1$. STATUS: asserted with a SKETCH (L279-295) built on a CITED global existence (Grass Thm 4.2.1) -- see Section 6. The bound is used for: $\psi_t\in C_b^1$, $\rho_t$ Lipschitz and bounded, $E_t$ Lipschitz, flow regularity, exponential velocity moments (Thm 1 proof, Sections 3,4,5).
- R4.2.2 `eq:score` (2.2) $\lambda(0)=0$, $\dot\lambda=-\sum_i\psi_t(z_i)\cdot\DF_i$. [D] from divergence-free particle flow ($F_N$ constant along flow) and (eq:vp) [one line; the divergence-freeness and the use of Liouville are the whole argument; it also needs $F_N(0)=f_{in}^{\otimes N}$].
- R4.2.3 (L312-313) For $\psi_t=\nabla_v\log f_t$: $\Pi_2h^Q_t=\psi_t(z)\cdot(Q*\rho_t)(x)$ and $\Pi_1\Pi_2h^Q_t=0$ "by integration in velocity" ($\int f_t\nabla_v\log f_t\,dv=0$). [D]
- R4.2.4 `eq:centred` (2.3) $\dot\lambda=\mathcal R+O(1)$ with $\mathcal R=-\frac1N\sum_{i<j}U^{K_\eps}_t(z_i,z_j)$. [S] "each projection occurs $N-1$ times" and (R4.2.5).
- R4.2.5 (L319-320) $\|E_t-K_\eps*\rho_t\|_\infty\lesssim\eps^2$ "by oddness and the Lipschitz bound on $\rho_t$"; with $N\eps^2\le1$. [S]
- R4.2.6 `eq:fixed` (2.4) = Prop 3 conclusion.
- R4.2.7 `eq:transfer` (2.5) $\PP(Z(t)\in S,\lambda(t)\le Bp)\le e^{Bp}\mu_t^{\otimes N}(S)$. [A] (immediate from $F_N\le e^{Bp}f^{\otimes N}$ on the event).
- R4.2.8 (L364-366) $|\lambda(t)-\lambda(s)|\le o(p)+3CBp(t-s)$ [D].
- R4.2.9 (L370-371) $|\dot\lambda|\lesssim N\eps^{-2}$ and $\Ent(F_N(t)|f_t^{\otimes N})=\EE\lambda(t)\lesssim p$. [A]

### Section 3
- R4.3.1 (L389-391) Bernstein's inequality: sum of independent non-negative variables bounded by $b$ with total mean $u$ is $O_A(u+pb)$ with parameter $A$ (conditional on centre of a row). [C-unreferenced; standard]
- R4.3.2 `eq:glz` (3.1) For symmetric $H$ centred in each variable ($\int H(z,z')d\mu(z')=0$ a.e.) and $q\ge2$: $\|\frac1N\sum_{i<j}H(z_i,z_j)\|_q\lesssim\sqrt q\|H\|_2+q\|H\|_{\rm op}+\frac{q^{3/2}}{\sqrt N}\|H\|_{{\rm row},2}+\frac{q^2}{N}\|H\|_\infty$. CITED from GLZ Thm 3.3, transferred to the undecoupled sum by random 2-colouring + Jensen [S, L403-407]; then $q=2Ap$ and Markov. Exact normalisations of the four terms are NOT verified against GLZ in this paper.
- R4.3.3 `eq:disjoint` (3.2) With $K_I\ge0$ depending on points in an ordered tuple $I$ of $r$ distinct labels, weights $0\le w_I\le1$ (possibly depending on all points), $U=\sum_Iw_IK_I$, $J=\max_i\sum_{I\ni i}w_IK_I$: for $n\ge1$, $\forall u>0$, $\PP(U\ge u,\ 2rnJ\le u)\le(2\EE\sum_IK_I/u)^n$. [S] L420-422; used with $n=\lceil Ap\rceil$.
- R4.3.4 (L466-471) $M:=(N\eps^2)^{-1}=N^{0.02}$, $C_{ik}$ def.
- R4.3.5 `eq:force` (3.3a) $\max_i\sum_k(|C_{ik}|+|C_{ki}|)\lesssim_ApM$ (prescribed deterministic... holds with parameter $A$). [S] "Bernstein ... row means are bounded after summation".
- R4.3.6 `eq:force` (3.3b) for any prescribed label set $I$: $\sum_i|\sum_{k\in I}C_{ik}|^2\lesssim_A\eps^{-1}$. [S] split at $b=N^{-1/4}$; outer part by Bernstein $\lesssim_Ab$ ($C_A(b+\sqrt{p/(Nb)}+p/(Nb^2))$); inner part $L_{ik}$, expectation $O(Nb^2)$ (distinct partners) and $O(1/\eps)$ (same partner); (eq:disjoint) applied to triples and pairs; uses $p^3M^2=N^{0.46}=o(\eps^{-1})=N^{0.51}$ [exponents checked].

### Section 4
- R4.4.1 `eq:primitive` (4.1) $P^l=\frac1N\int_0^l(1-s/l)U_{t+s}(z_s,z'_s)ds$, $B^l=\frac1{Nl}\int_0^lU_{t+s}(z_s,z'_s)ds$ ($l=m,\tau$), $U=U^{K^\tau}$, $z_s=\phi_{t+s,t}(z)$. Centred since $\phi_{t+s,t}$ transports $\mu_t$ to $\mu_{t+s}$. [D]
- R4.4.2 `eq:translation` (4.2) $\D_NP^l_{ij}=-U_{ij}/N+B^l_{ij}+g^l_{ij}\cdot\DF_i+g^l_{ji}\cdot\DF_j$, $g^l=\nabla_vP^l$ (first velocity). "Translation of the integrals" [S].
- R4.4.3 (L525-532) For $R_s=x_s-x'_s$, $u=v-v'$: a visit to $|R_s|\le Cr$ in $[0,l]$ implies $|R_0|\lesssim r+l|u|$, $\sup_s|\dot R_s-u|\lesssim l(r+l|u|)$ (Lipschitz field integrated twice); if $|u|\ge r$ the duration of visits $\le Cr/|u|$ for $N$ large. [S]
- R4.4.4 `eq:caps` (4.3) On each dyadic shell $\eps\le r\le2\tau$: $|P^l|+l|B^l|\lesssim\frac1{Nr\langle u\rangle}$, $|g^l|\lesssim\frac l{Nr^2}$; for $l=\tau$ the last gains $1/\langle u\rangle$. [S] L541-546.
- R4.4.5 `eq:rows` (4.4) $N\||P^l|+l|B^l|+|g^l|\|_{{\rm row},1}\pc l\tau$, $N^2\||P^l|+l|B^l|\|^2_{{\rm row},2}\pc l$. [S]
- R4.4.6 `eq:pairs` (4.5) with parameter $A$: $|\sum_{i<j}P^\tau_{ij}|+|\sum_{i<j}B^\tau_{ij}|=o(p)$ and $\frac1N|\sum_{i<j}U^{K_\eps-K^\tau}_{ij}|\lesssim Ap$. [S] via (eq:glz) applied to $NP^\tau/\tau$, $NB^\tau$, $U^{K_\eps-K^\tau}$: squared row norms $\pc1/\tau$, sups $\pc1/(\tau\eps)$, operator norms by Schur's test $\pc\tau$, $\pc\tau$, $O(1)$ (third: local integrability of $K$, bounded spatial density); $p\tau\to\infty$, $p/(N\tau\eps)\to0$.
- R4.4.7 (L576-582) def of $I,H$; claim $N\|H\|_{{\rm row},1}\pc1$ since $N\tau r_0^2=Nm^3=1$. [A]
- R4.4.8 `eq:visit` (4.6) A visit to radius $Cr$ in $[0,\tau]$, $r\le2\tau$, implies $H\gtrsim\min(1,r_0^2/r^2)/\langle u\rangle$. [S]
- R4.4.9 `eq:weights` (4.7) $w_i=\chi(D_0^{-1}\sum_{k\ne i}H_{ik})$; $P=\sum_{i<j}(w_iw_jP^\tau_{ij}+(1-w_iw_j)P^m_{ij})$. [Def]
- R4.4.10 `eq:active` (4.8) If $w_i>0$: $\sum_k|C_{ik}|\lesssim_AD_0M$, $\sum_j(|g^\tau_{ij}|+|g^\tau_{ji}|)\pc D_0\tau M$. [S]
- R4.4.11 (L603-610) $\Gamma(y,y')=N\int|g(y,z)||g(y',z)|d\mu(z)$, $g=g^\tau$: $\|\Gamma\|_\infty\pc\tau^3M$, $N\|\Gamma\|_{{\rm row},1}\pc\tau^4$. [A]
- R4.4.12 `eq:good` (4.9) Applying Lemma 4 to $H$ and normalised $\Gamma$, intersecting: $\calG$ omitting $O(p)$ labels with $\forall i\in\calG$: $w_i=1$ and $\sum_{i'\in\calG}\Gamma(z_i,z_{i'})\pc D_0\tau^3M$ (diagonal included by sup bound); measurable choice, e.g. first in an ordering. [S]
- R4.4.13 (L626-630, unlabelled display) $\max_i\sum_{j\ne i}(l^{-1}|P^l_{ij}|+|B^l_{ij}|)\pc\tau+\frac p{Nl\eps}=o(1)$ and $\max_i\sum_{j\ne i}(|g^m_{ij}|+|g^m_{ji}|)\pc m(\tau+pM)$, $l=m,\tau$. Consequence: changing times on pairs incident to omitted labels costs $o(p)$ in (eq:pairs); short derivative terms cost $o(p)$ by (eq:force) since $m(pM)^2=o(1)$. [S]
- R4.4.14 (L636-645) $|\D_Nw_i|\pc\tau^{-1}+\tau pM/r_0+p/m\pc N^{0.474}$; uses $\max_i|v_i|\lesssim_Ap$. [S] exponents checked ($0.4733$).
- R4.4.15 (L646-657) For $w_i>0$, split at $b=N^{-0.36}$: $|\sum_{j\ne i}w_jP^l_{ij}|\pc D_0(\frac1{N\eps}+\frac b{Nr_0^2})+\tau b+\sqrt{p\tau/N}+\frac p{Nb}\pc N^{-0.485}$, both times. Then product with R4.4.14 tends to 0, and since $\D_Nw_i=0$ when $w_i\in\{0,1\}$, only $O(p)$ labels contribute. [S] exponents checked.
- R4.4.16 (L661-663) Restricting $i,j$ to $\calG$ costs $\pc D_0^2\tau M^2=o(1)$ per omitted label by (eq:active). [A]
- R4.4.17 `eq:last` (4.10) $|\sum_{i,j\in\calG}\sum_{k\ne i}g_{ij}\cdot C_{ik}|=o(p)$. Proved by cases:
  * R4.4.17a ($j=k$) $k_a(s)=(\eps+|R_s|)^{-a}$; $a=2,3$, $0\le s\le\tau$: $\int k_2(0)k_a(s)d\mu(z')\pc(\eps+s)^{1-a}$ [S: conditional visit probability $\le C\min(r^3,r'^3,r^3r'^3/s^3)$ using $\partial_{v'}x_s'=s(\mathrm{Id}+O(s^2))$ and bounded density]; differentiating (eq:primitive) costs $k_2(s)+sk_3(s)$ (+$C/N$); expectation $\pc1+\int_0^\tau(\frac1{\eps+s}+\frac s{(\eps+s)^2})ds\pc1$; with (eq:active) and (eq:disjoint) ($r=2$) gives $o(p)$.
  * R4.4.17b ($j\ne k$, two partners) random 2-colouring; keep $i,k\in I$, $j\in J$; $X_j=\sum_{i\in I\cap\calG}g(z_i,z_j)\cdot a_i$, $a_i=\sum_{k\in I}C_{ik}$; $\sum_i|a_i|^2\lesssim_A\eps^{-1}$; for each prescribed $\calG$: $\sum_{j}\EE_{z_j}|X_j|^2\le\sum_{i,i'}\Gamma|a_i||a_{i'}|\pc D_0\tau^3M/\eps=N^{0.135}$ [checked]; for actual $\calG$: $|X_j|\pc D_0^2\tau M^2=N^{-1/12}$ [checked]; Laplace trick $e^x\le1+x+2x^2$ ($|x|\le1$), $1+x+2x^2>0$, $x=\pm N^{0.002}X_j$, product of polynomials integrated over $J$ variables: conditional integral $\le\exp(C_AN^{0.139}\log^CN)$; probability of exceeding $pN^{-0.001}$ is $\le2\exp(-cN^{0.141})$ absorbing the $\exp(O(p\log N))$ choices of $\calG$ [S, exponents checked].
  * R4.4.17c (colouring) by Fubini+Markov, outside probability $e^{-Ap}$ the proportion of failing colourings $\le N^{-10}$ (increased parameter in eq:force); they cost negligible by $|C_{ik}|\lesssim M$ and (eq:caps); chosen $\calG$ independent of colouring; each distinct triple kept with probability $1/8$. [S]
- R4.4.18 (L739-746) Assembly: (eq:pairs), (eq:translation), (eq:weights) give (eq:fixed); derivatives a.e.; $P$ Lipschitz, locally Lipschitz in time by translation; polynomial bounds on $\D_NP$ for $|V|\le N^2$; volume-preservation gives the identities along a.e. trajectory for a.e. time. [A]

### Section 5
- R4.5.1 Remark 5 claim ($\EE\sup|Z_1-\bar Z_1|^2\lesssim1/(N\eps)$) -- see Remark 5.
- R4.5.2 Remark 6 claims (a)-(d) -- see Remark 6.
- R4.5.3 Remark 7 CLT claim -- see Remark 7.
- R4.5.4 (L750-751) "The estimates for independent points can now be used at positive times by (eq:log) and (eq:transfer), taking $A$ large." [A] key transfer principle for Section 5 (and it requires eq:log on the event $\lambda\le Bp$ with $B$ fixed).

## 6. External results used

| # | Result | What exactly is used, where | Status in paper |
|---|---|---|---|
| E1 | Global existence of classical VP solution with bounded spatial density: Grass thesis [Grass, Thm 4.2.1] | Existence of $f$ on $[0,T+1]$, $\rho_t\in L^\infty$ uniformly (L281-282), "using time reversal for $t<0$" to get $[-1,T+1]$. Needed for (eq:bounds) (2.1), thus everywhere | CITED only; hypotheses of Grass Thm 4.2.1 (compact support? decay? regularity class) NOT stated nor checked against D1 (non-compactly supported data, exponential velocity moment) |
| E2 | Derivation of (eq:bounds) from E1 | velocity bound via bounded acceleration (field integral split at radius one), propagation of exponential velocity moment, log-Lipschitz modulus $Cr(1+|\log r|)$ of the field, Hölder flow and inverse, Hölder $f_t$, variation equation $C^\alpha$ flow derivatives, chain rule, second Poisson estimate for $\nabla^2E_t$, transport of $\log f_t$ | SKETCHED (L279-295), ~15 lines; no precise statements |
| E3 | Potential/Poisson estimates for $E=K*\rho$: bound of $E$ by $\|\rho\|_1,\|\rho\|_\infty$; log-Lipschitz modulus; Hölder gradient ($\rho\in C^\alpha\Rightarrow\nabla E\in C^\alpha$); $\nabla^2E$ bounded (Schauder-type) | §2.1; also Remark 7 ($b_s\in C^2_b$); local integrability of $K$ (Schur test, L563) | NOT cited, NOT proved: invoked as "Poisson estimates", "usual modulus" |
| E4 | ODE well-posedness / flows: particle system (Lipschitz field $O(\eps^{-3})$), VP characteristics $\phi_{t,s}$ with $E_t\in C_b^2$, volume preservation (Liouville), flow derivatives by variation equation, $\partial_vx_s\approx s\,\mathrm{Id}$ | throughout; Liouville for $F_N$ constant along flow (L299-300) | NOT cited; divergence-freeness of particle vector field stated (L299) |
| E5 | Transport of densities: $f_t=f_s\circ\phi_{s,t}$, $\phi_{t+s,t}$ pushes $\mu_t$ to $\mu_{t+s}$ (L515) | §2, §4.1 | Stated without proof |
| E6 | Bernstein inequality (non-negative bounded independent sums, conditional on centre of a row) | L389-391, (eq:force), Lemma 4 sketch, Remark 6, §4.3 | Stated, not cited |
| E7 | Giné-Latała-Zinn, moment inequality for degenerate decoupled $U$-statistics [GLZ, Thm 3.3] | (eq:glz), used in (eq:pairs) (§4.1) and referenced as main tool; decoupling via random 2-colouring + Jensen done in 5 lines (L403-407) | CITED; instantiation (normalisations of the four terms) not verified |
| E8 | Markov, Fubini, union bound, Gronwall, dominated convergence, Cauchy-Schwarz, Schur test | throughout | standard, uncited |
| E9 | Superadditivity of relative entropy on blocks, symmetry, Pinsker's inequality | end of proof of Theorem 1 | stated, no citation, no proof |
| E10 | Relative entropy $=\EE\lambda$ | Theorem 1 proof | definitional |
| E11 | Rev3 (unpublished): Sections 2-5 (other cutoffs), 1-2 (marginal rates), 6 (collision count limit), 7 (fluctuation path space) | Remarks 2, 6(d), 7 | CITED; NOT used for Theorem 1/Prop 3/Lemma 4. Not formalisable here (long version is the sibling target) |
| E12 | Literature BH, HJ, HJ2, BP, LP (Thm 4.2), Grass (Thm 2.0.1), FHP (Thm 2.1), JW, JW2, CJPW (Thm 1.3), BDJ, DJ, DJeq | Section 1.5 only | historical; not used |

## 7. What Theorem 1 assumes of $f$; derived vs cited
- Assumed (text L273-278, L160-162, L281-282): $f$ is a CLASSICAL solution of (eq:vp) with data $f_{in}$ existing on $[-1,T+1]$ (negative times by time reversal $v\to-v$), with bounded spatial density, satisfying (eq:bounds): $f_t(x,v)\lesssim e^{-c'|v|}$ and $\|\nabla\log f_t\|_{C_b^1}+\|E_t\|_{C_b^2}\lesssim1$ on $[-1,T+1]$ (so $\ge$ $C^2$ regularity in $z$ of $\log f_t$ and $C_b^2$ field); $f_t>0$ (needed for $\lambda$). The Theorem statement itself only says "let $f$ solve (eq:vp) with the same initial datum"; uniqueness within the class is not discussed.
- CITED: global existence of the classical solution and bounded density (Grass Thm 4.2.1) on $[0,T+1]$.
- DERIVED/SKETCHED in paper (L279-295): all of (eq:bounds) from the cited existence + (eq:data) + Poisson estimates, via: local comparability (bounded $\nabla\log f$) giving initial velocity decay; bounded acceleration; propagation of exponential moment; log-Lipschitz field; Hölder flow; variation equation; chain rule; second Poisson estimate for $\nabla^2E$; transport of $\log f_t$. Sketch only.
- Time interval usage: $s\in[-\tau\log^2N,\tau\log^2N]$ in $I$ requires $t+s\ge-1$; $P^l$ requires $t+s\le T+\tau\le T+1$; Prop 3 requires $\psi_t$ on $[-1,T+1]$. The constants in "$\lesssim$" claimed to depend only on $T$ and (eq:data) bounds -- but depend on Grass's constants (not tracked).

## 8. Counts
- Numbered environments: 7 (1 theorem, 1 proposition, 1 lemma, 4 remarks). Formal definitions: 0 (about 30 in-text definitions). Labelled equations: 27 (particles, vp, data, log, tv, bounds, score, centred, fixed, transfer, glz, disjoint, force, primitive, translation, caps, rows, pairs, visit, weights, active, good, last, plus labelled equations numbered in Section 4 are caps/rows/pairs/visit/weights/active/good/last/primitive/translation: total 23 with `\label{eq:...}`). Unlabelled claim items R4.* recorded: about 50. External citations used mathematically: 2 (Grass Thm 4.2.1, GLZ Thm 3.3) plus 1 unpublished (Rev3, remarks only); 12 more in literature review only. Uncited standard tools: Poisson/Schauder estimates, Bernstein, Pinsker, Liouville, entropy superadditivity, ODE theory.

## 9. Queries (ambiguous, apparently wrong, or inconsistent)
Q1. Theorem 1 does not state the class of $f$; "classical solution bounds (eq:bounds)" appear only in the text. Existence for non-compactly supported data (merely exponential velocity moment and bounded $\nabla\log f_{in}$) is delegated to a thesis theorem whose hypotheses are not recorded; the conclusion "bounded spatial density" plus (eq:bounds) is only sketched. For Lean, (eq:bounds) must be taken as a hypothesis (or its proof formalised from E1, which is itself an external theorem).
Q2. Uniqueness of $f$ and identification of the Vlasov flow: $\phi_{t,s}$ needs $E_t$ Lipschitz for all $t\in[-1,T+1]$ and measurable/continuous in $t$; not stated.
Q3. Prop 3 is stated for an arbitrary family $\psi_t$ ($C_b^1$, continuous), but the proof uses $\mu_t$ and $f_t$ in an essential way (characteristics, centring); where the normalisation $\int f\psi\,dv=0$ is used for general $\psi$ (Prop 3, Remark 7) is not explicit: $U^Q$ is defined with both centrings so $\mathcal R$ is fine, but R4.2.3 (vanishing of $\Pi_1\Pi_2h$) is only valid for $\psi=\nabla_v\log f$. Dependence of $C$ on $\|\psi\|_{C_b^1}$ not stated. The sign of the quadratic term differs between (eq:centred) ($+\mathcal R$) and Remark 7 ($-\mathcal R$) because the structure differs; harmless but should be checked.
Q4. Prop 3: "$|P|=o(p)$" uniformly in $A$? and "$N$ sufficiently large depending on $A$" together with "$C$ independent of $A$" -- the $o(p)$ rate and the $N$-threshold depend on $A$; in Thm 1 proof $A=3B$ with $B$ doubling (finitely many steps) so this is OK but needs explicit bookkeeping.
Q5. (eq:transfer) is stated with $\lambda\le Bp$ but the proof applies it with $\lambda\le2Bp$ (stopping level), with $A=3B$: $e^{2Bp}e^{-3Bp}=e^{-Bp}$. Consistent only if (eq:transfer) is read for arbitrary $B$ (fine) but the text says "By (eq:transfer), the probability of failure ... is at most $e^{-Bp}$" without the $2B$.
Q6. Proof of Thm 1: stop rule is "when $\lambda$ reaches $2Bp$" (upper side only) while conclusion is for $|\lambda|$; the lower bound is obtained from $|\lambda(t)-\lambda(s)|\le\dots$ (two-sided) starting from $\lambda(0)=0$, fine, but the restart conditions use $\lambda(s)\le Bp$ only; the chaining of exceptional events over steps (and Fubini over $s$) is not written.
Q7. "$\Ent=\EE\lambda\lesssim p$": needs $\EE\lambda$ on the bad event of probability $O(N^{-D})$ with $|\lambda|\le CN\eps^{-2}T$; $\lambda$ is not sign-controlled, so the contribution requires $|\lambda|\lesssim N\eps^{-2}$ (follows from $|\dot\lambda|\lesssim N\eps^{-2}$ and $\lambda(0)=0$). OK but is an uncited step. Also "superadditivity on $\lfloor N/k\rfloor$ blocks" gives $\Ent(F^{(k)})\le\Ent(F_N)/\lfloor N/k\rfloor$, so $\le2kp/N$ for $k\le N$ -- factor 2 hidden in $C$.
Q8. Lemma 4: hypothesis $0\le H\le1$, but $H$ of §4.2 satisfies only $H\le2$ and $\Gamma$ is rescaled by $C(\log N)^C\tau^3M$; "$N\sup_z\int H\pc1$" is checked as $N\|H\|_{\rm row,1}\pc1$ (R4.4.7). "Every base is at most $D_0^{-1/3}$ for large $N$" and the count $\sum_ak_a\ge p$ are asserted. "Used only once" but applied twice (to $H$ and to $\Gamma$, jointly).
Q9. (eq:glz): normalisation of the four norms relative to $N$ and the meaning of $\|H\|_2$, $\|H\|_{\op}$, $\|H\|_{{\rm row},2}$ to be checked against GLZ Thm 3.3 (decoupled, degenerate, $q\ge2$); $H$ in (eq:pairs) is applied to $NP^\tau/\tau$ and $NB^\tau$ which are not symmetric as written ($P^\tau_{ij}$ with $U$ symmetric in $(z,z')$? $U^Q$ is symmetric since $h$ is symmetric for odd $Q$; ok) -- symmetric ($h^Q(z,z')=h^Q(z',z)$ for odd $Q$) but the symmetry of $P^l_{ij}$ also needs $\phi$ commuting with the swap, true.
Q10. (4.2) the definition of $\D_N$ on $P^l$: $z_s=\phi_{t+s,t}(z)$ depends on $t$ and $z$; the identity (eq:translation) requires $\D_N(\phi_{t+s,t}(z_i))$ computation giving the extra $g\cdot\DF$ terms; only $g^l_{ij}\cdot\DF_i$ (derivative in first velocity, via $\partial_v$ of the characteristic) is displayed; other partial derivatives ($\nabla_x$-direction? and $\nabla_{v'}$) contribute through $\dot V_i-E(X_i)=\DF_i$ only via $v$: fine, but the shown formula omits the $\partial_x$ terms which cancel by translation; this cancellation is "translation of the integrals".
Q11. Tail estimate for $|X_j|$ (L716-717): "for the actual choice of $\calG$ ... holds only on the samples under consideration": then a majorisation of the exponential by a product of polynomials is used on the event of pointwise bounds; the measurability and the union over $\calG$ ($\exp(O(p\log N))$ choices) interplay with the colouring: delicate; sketch only.
Q12. In Remark 6: "$p^3=o(N^2\eps^3)$": $p^3=N^{0.42}$, $N^2\eps^3=N^{0.47}$ ok. "A visiting pair contributes at least one to $H_{ij}(0)+r^{-1}\int_0^TH_{ij}dt$": the interacting particles' relative motion is near-rectilinear with cutoff $\eps$; not argued. The statement is for $r\ge\eps$ (including $r=\eps$) while cutoff force is applied at radius $\eps$.
Q13. Introduction (L82-97): $q_r(z)\asymp_{z,T}r^2$ needs positivity of $f_t$ on balls (provided by $f_{in}>0$ and the flow), the bound "$O_T((1+|v|)r^3)$ by (eq:bounds)" etc.; sketch-level; motivational only.
Q14. $f_t(z)$ defined "$t\ge0$" (L124), later used on $[-1,T+1]$.
Q15. Numerology all checked: $\eps=N^{-0.51}$, $p=N^{0.14}$, $\tau=N^{-0.1333}$, $m=N^{-0.3333}$, $r_0=N^{-0.4333}$, $M=N^{0.02}$, $D_0=N^{0.005}$; $p\tau\to\infty$ ($N^{0.0067}$), $m(pM)^2=N^{-0.0133}$, $p^3M^2=N^{0.46}<\eps^{-1}=N^{0.51}$, $|\D_Nw|\le N^{0.4733}$, row cancellation $N^{-0.485}$ (largest term $D_0/(N\eps)$), product $N^{-0.011}$, $N^{0.135}$, $N^{-1/12}$, $N^{0.141}$, TV exponent $-43/100$. These are all tight (small margins: $0.0067$, $0.011$, $0.0133$); every one must be proved with explicit polylog slack in Lean.
Q16. Typos/loose points: abstract says "cutoff at $N^{-51/100}$" ok; (eq:force) "for any prescribed set of labels $I$" holds with parameter $A$ for a fixed $I$ (not uniformly in $I$); the union over $I$ in R4.4.17b relies on the colouring being random and independent of the points.
