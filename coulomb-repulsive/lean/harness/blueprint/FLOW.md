# D2a — F1–F3 singular-core flow and actual law (D01, D02)

Actual declarations in RepulsiveChaos/Infra/Flow.lean and Setting/Law.lean. Below gives complete mathematical route for the two blocking audit items. All nodes OPEN in skeleton; no extra flow assumption in headline.

## F1 core and regularized flows (~150+100+200+200+200 lines)
Let ε>0, 0<σ<1, 0<η≤ε. Let A=ε^{σ−3}. For r≤ε, K=A r^-σ x. Its norm A r^{1−σ}≤A ε^{1−σ}=ε^-2, tends to zero as r→0, hence continuous there. At r=ε, both K values ε^-3 x; for r≥ε outer |K|=r^-2≤ε^-2. Off zero and away from ε derivative is:
D K_inner(x)h = A r^-σ (h−σ n⟨n,h⟩)
D K_outer(x)h = r^-3(h−3n⟨n,h⟩).
Eigenvalues inner A r^-σ tangential and (1−σ)A r^-σ radial; norm≤A r^-σ. Outer norm≤2 r^-3 (triangle bound 4 also). For η extension inside η, Kη=Aη^-σ x, derivative constant Aη^-σ. Values agree exactly at η and ε. Bound norm inside η ≤Aη^{1−σ}≤ε^-2. Every line segment crosses each sphere at at most two parameter values (solve quadratic norm squared; constant segment trivial). On intervening open intervals derivative norm ≤L=max(Aη^-σ,4ε^-3); by one-dimensional fundamental theorem/mean value and continuity at endpoints, |Kη(x)−Kη(y)|≤L|x−y|. This proves `continuedForce_bound` with L as NNReal. On |x|,|y|≥η, if η≤ε, use equality with extension and its Lip; if η>ε use extension with min(η,ε), proving `coreForce_secant`.
Particle field regularized: for Z,Z' in sup-norm product Config, velocity component diff≤‖Z−Z'‖, force diff ≤q Σ_{j≠i} L(‖Xi−Xi'‖+‖Xj−Xj'‖)≤2L‖Z−Z'‖ for N≥1, and if N=0 both configuration empty unique. Thus field continuous globally Lipschitz, uniform in time. Use Part A `exists_global_solution` and uniqueness (IsSolOn.eq_of_lt or timeDep flow uniqueness on compact interval). `regularFlow` equals unique selected path, comp via time shift both solve same autonomous ODE. For Lipschitz dependence Gronwall gives ‖Φ_t Z−Φ_t Z'‖≤exp(L'|t|)‖Z−Z'‖. Joint continuity from this and time continuity at fixed Z. Acceleration norm≤q(N−1)ε^-2≤ε^-2, so ‖Vi(t)‖≤‖Vi(0)‖+|t|ε^-2; displacement ≤|t|‖Vi0‖+t² ε^-2/2≤ stated bound. Use integrals of derivative on [min 0 t,max 0 t] with orientation; N=1 force empty. For volume split Config into positions+velocities by A splitCLM, generic Hamiltonian field G(X) independent V. Linear/volume equivalence proved by product permutation in A; instantiate hamFlow_measurePreserving, which only needs globally Lip, not IsCutoffKernel nor differentiability at kink.
Names verified in A source: CoulombCutoff.exists_global_solution, IsSolOn, IsSolOn.eq_of_lt, hamFlow_measurePreserving, splitCLM, particleForce, particleField. Pinned #check list to be run with these imports. Nonvacuity: e.g. ε=1/4, η=1/8, σ=1/10, arbitrary N≥1 and initial Z, constants before Z; no η-independent Lip bound on true kernel.

## F2 (D02) collision tube, consistency and entire good set (~100+140+140+150+120 lines)

### Tube bound, exact proof
Fix N≥1, box R≥0, horizon m≥0; define Tη as collisionTube ε σ η R m. For 0<η≤min ε 1 choose V=R+m ε^-2, Xbound=R+mR+m² ε^-2, B=1+max(V,Xbound), all independent of η. On initial ball ‖Z‖≤R, each |Vi|≤V and |Xi|≤Xbound, so for any s,t∈[-m,m] relative distance difference ≤2V|s-t| by integrating position derivative. Mesh step η/[2(V+1)] with endpoints (if m=0 one point). Number K≤2+4m(V+1)/η. If a pair reaches distance≤η, one mesh time within this step has distance≤2η. For fixed pair i≠j and time grid point u, image of initial ball lies in box B so set of data hitting that grid tube is contained in Φ_u⁻¹(S_ij), S_ij={‖Y‖≤B, ‖Xi−Xj‖≤2η}. Volume preservation F1 gives volume ≤volume(S). For N≥2 integrate over Xi conditional on other positions/velocities: allowed Xi in ball(Xj,2η), volume c₃(2η)³ (A radial/translation product identities). Other 2N−1 coordinates in radius B, finite product constant C_{N,B}; so ≤Cη³, also measurable. Union ≤N² K Cη³≤C_{N,R,m,ε}η² since η≤1, C before η. N=1 tube empty. Measurable actual tube since t↦r continuous and joint continuous, minimum of each pair on compact [-m,m] continuous in Z (uniform in compact t via local joint continuity, parametric min theorem or prove via sequential compactness), finite union of closed sublevel sets with box. If proving via countable dense set with ≤η use r<η+1/k and ∩k; equality included. This proves `collisionTube_bound`.

### Agreement
For smaller η'≤η and regularized path γ_η with min distance>η over [-m,m], γ_η solves γdot=true-field=η'-field on that interval (pointwise equality; every pair away from η). It has same initial Z, so uniqueness of globally Lip η'-field gives equality entire window in both directions, hence safe at η' (strict). In particular n'≥n etaSequence monotone, `safeWindow_agreement`. Also any two entire collision-free true paths with same initial Z have min pair distance over [-m,m] strictly positive (finite pairs, compact continuity); for some η both≥η, so both solve same regularized ODE there. For N=1 vacuous min condition, any η works. Uniqueness for all integer m→entire. This is important because no global true-field Lip.

### Good set and a.e. existence
η_n=min(ε,1)/2^(n+1)>0, inverse scale squares summable. For fixed R,m natural, tube bounds give Σ_n volume(Tη_n)<∞. By first Borel–Cantelli (or elementary measure of ⋂_n ⋃_{k≥n} Tη_k ≤ lim tail sum=0) almost every initial point in B_R has a tail of n for which **no pair reaches η_n anywhere in [-m,m]**. This is strict safeWindow. Take countable union of these null sets over natural m,R; for every remaining point in some B_R all horizons safe. `∀ m, ∃ n, safeWindow` measurable (each minimum predicate open; countable union/intersection), complement null.
Conversely:
- If entire collision-free path γ exists, for fixed m compactness gives min distance positive over all pairs. Choose n with η_n smaller; γ solves same regularized ODE, so safe. N=1 as above.
- If each m has a safe n, choose *least* n (Nat.find, predicate decidability via classical locally), define γ(t) from regularized flow on integer horizon ceil|t|+1. Any two safe approximants from windows m₁,m₂ agree on overlap by comparing a finer n≥both. Hence γ locally equals regularized solution on an open neighbourhood of each time (choose horizon >|t|+1), true field there away zero. Initial correct, collision-free each t. Thus exactly `goodInitial_characterize` and uniqueness.
No uncountable intersection of probabilistic events and no different null set at each real time.
Names: Part A hamFlow_measurePreserving, mathlib finite product and Haar volume of ball, measure_iUnion_le, standard geometric series. Check exact Borel APIs with #check; no need external collision theorem. Nonvacuity: regular path existence all configurations, on good set complement volume zero; N≥1, parameters before R,m and C before η.

## F3 group, measurability, volume, density (~120+150+120+120+120 lines)
Time translate unique entire path γ_Z: γ_Z(t+s) is entire collision-free trajectory from γ_Z(t); hence good set invariant. Group Φ_s(Φ_t Z)=Φ_{s+t} Z on it by uniqueness. Off good set Φ_t identity, invariant complement, group everywhere. Particle relabeling commute with field by finite sum permutation, translates path and good membership, hence permutation equivariance. These prove group part of particleFlow_facts.
Joint measurability: on each Borel subset where natural integer horizon m=ceil|t|+1 and least successful n for that m have fixed values, (t,Z)↦Φ_t Z equals jointly continuous regularFlow. The successful predicates only on Z are Borel; least n event = safe_n ∩ all earlier failures (finite). Partition into countably many such cells plus complement where Φ_t Z=Z, hence jointly Borel. Uniqueness identifies Classical.choose-defined particleFlow with this deterministic selection. Every time t, approximants eventually equal true flow a.e. (choose horizon m>|t|; if n sufficiently large safe). For any Borel set U, 1_{regularFlow_n(t)∈U}→1_{Φ_t∈U} almost everywhere, applying Fatou for nonnegative ENNReal indicators yields μ(Φ_t^-1 U)≤liminf μ(reg_n^-1 U)=μ(U) (infinite allowed). Same for -t. Joint Borel and inverse group give equality: apply second inequality to V=Φ_t^-1 U, then μ(U)=μ(Φ_-t^-1 V)≤μ(V). This works for ALL Borel U, not just open; do not use continuous-limit lemma that assumes global continuous flow. Obtains MeasurePreserving.
Density: product law f0 dz via Part A initialLaw_eq_withDensity (or exact product Fubini) equals volume.withDensity of product initial values (probability by f0 normalized). Pushforward under Φ_t preserving volume with Borel inverse is withDensity of ∏ f0((Φ_-t Z)i). Use Part A map_withDensity_of_measurePreserving or directly integrals of indicators and inverse map. Our particleDensity zero outside good differs only on null set since good invariant and f0 absolutely continuous, equality of withDensity by a.e. congruence; joint measurable since f0 continuous and Φ joint Borel, good Borel. On good:
particleDensity(t,Φ_t Z)=∏ f0((Φ_-t∘Φ_t Z)i)=∏ f0(Z_i)>0 exactly. Law probability because measurable map of product probability. No hypothesis of Lebesgue decomposition or arbitrary densities. This theorem F3 is stated next to main in imported module, and headline uses actual particleLaw.
Nonvacuity: f0 given by S4, good conull and all times preserve volume; F1–F3 constants before initial configuration and all t; no probability-space selection. Names: Part A initialLaw_eq_withDensity, map_withDensity_of_measurePreserving, particleField_comp_perm, pi_map_perm (last two source patterns, import Entropy only if needed), Mathlib Measure.pi and withDensity, Fatou lintegral_liminf_le.


## Exact Lean interfaces (D2a checkpoint)

### coreForce_bound

Nonvacuity / order: ε=1,σ=1/2; bound determined by ε.

```lean
theorem coreForce_bound {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) :
    Continuous (coreForce ε σ) ∧ ∀ x, ‖coreForce ε σ x‖ ≤ ε ^ (-2 : ℝ)
```

### coreForce_secant

Nonvacuity / order: ε=1,σ=1/2,η=1/2; L before x,y.

```lean
theorem coreForce_secant {ε σ η : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Pos, η ≤ ‖x‖ → η ≤ ‖y‖ →
      ‖coreForce ε σ x - coreForce ε σ y‖ ≤ L * ‖x-y‖
```

### continuedForce_bound

Nonvacuity / order: ε=1,σ=1/2,η=1/2; L before x,y.

```lean
theorem continuedForce_bound {ε σ η : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (hη : 0 < η) (hηε : η ≤ ε) :
    (∃ L : NNReal, LipschitzWith L (continuedForce ε σ η)) ∧
    (∀ x, ‖continuedForce ε σ η x‖ ≤ ε ^ (-2 : ℝ)) ∧
    (∀ x, η ≤ ‖x‖ → continuedForce ε σ η x = coreForce ε σ x)
```

### regular_trajectory_exists_unique

Nonvacuity / order: N=1, ε=1,σ=η=1/2; no initial restriction.

```lean
theorem regular_trajectory_exists_unique {N : ℕ} {ε σ η : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hη : 0 < η) (hηε : η ≤ ε)
    (Z : Config N) :
    ∃! γ : ℝ → Config N, IsRegularTrajectory ε σ η Z γ
```

### regularFlow_facts

Nonvacuity / order: N=1 is free motion; fixed ε determines bound before Z,t.

```lean
theorem regularFlow_facts {N : ℕ} {ε σ η : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hη : 0 < η) (hηε : η ≤ ε) :
    Continuous (fun p : ℝ × Config N => regularFlow ε σ η p.1 p.2) ∧
    (∀ Z : Config N, regularFlow ε σ η 0 Z = Z) ∧
    (∀ s t (Z : Config N), regularFlow ε σ η s (regularFlow ε σ η t Z) =
      regularFlow ε σ η (s+t) Z) ∧
    (∀ t, MeasurePreserving (regularFlow (N := N) ε σ η t) volume volume) ∧
    (∀ (Z : Config N) (t : ℝ) (i : Fin N),
      ‖(regularFlow ε σ η t Z i).2‖ ≤ ‖(Z i).2‖ + |t| * ε ^ (-2 : ℝ) ∧
      ‖(regularFlow ε σ η t Z i).1 - (Z i).1‖ ≤
        |t| * ‖(Z i).2‖ + t^2 * ε ^ (-2 : ℝ))
```

### collisionTube_bound

Nonvacuity / order: N=1 empty tube; C after N,ε,σ,R,m before η.

```lean
theorem collisionTube_bound {N : ℕ} {ε σ R m : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hR : 0 ≤ R) (hm : 0 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η ≤ min ε 1 →
      MeasurableSet (collisionTube (N := N) ε σ η R m) ∧
      volume (collisionTube (N := N) ε σ η R m) ≤ ENNReal.ofReal (C * η^2)
```

### safeWindow_agreement

Nonvacuity / order: N=1 always safe; no adjustable constants.

```lean
theorem safeWindow_agreement {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (m n n' : ℕ) (hn : n ≤ n') (Z : Config N)
    (hsafe : safeWindow δ σ m n Z) :
    safeWindow δ σ m n' Z ∧
    ∀ t ∈ Icc (-(m : ℝ)) (m : ℝ),
      regularFlow (coreRadius δ N) σ (etaSequence δ N n') t Z =
        regularFlow (coreRadius δ N) σ (etaSequence δ N n) t Z
```

### goodInitial_characterize

Nonvacuity / order: N=1 free path; N,δ,σ before good set.

```lean
theorem goodInitial_characterize {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) :
    (∀ Z : Config N, Z ∈ goodInitial δ σ ↔ ∀ m : ℕ, ∃ n : ℕ, safeWindow δ σ m n Z) ∧
    MeasurableSet (goodInitial (N := N) δ σ) ∧
    volume ((goodInitial (N := N) δ σ)ᶜ) = 0 ∧
    (∀ Z : Config N, Z ∈ goodInitial δ σ → ∃! γ, IsEntireTrajectory δ σ Z γ)
```

### particleFlow_facts

Nonvacuity / order: N=1 free path; no adjustable constants.

```lean
theorem particleFlow_facts {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    Measurable (fun p : ℝ × Config N => particleFlow δ σ p.1 p.2) ∧
    (∀ Z : Config N, Z ∈ goodInitial δ σ → IsEntireTrajectory δ σ Z (fun t => particleFlow δ σ t Z)) ∧
    (∀ Z : Config N, particleFlow δ σ 0 Z = Z) ∧
    (∀ s t (Z : Config N), particleFlow δ σ s (particleFlow δ σ t Z) =
      particleFlow δ σ (s+t) Z) ∧
    (∀ t (Z : Config N), particleFlow δ σ t Z ∈ goodInitial δ σ ↔ Z ∈ goodInitial δ σ) ∧
    (∀ t, MeasurePreserving (particleFlow (N := N) δ σ t) volume volume) ∧
    (∀ t (π : Equiv.Perm (Fin N)) (Z : Config N),
      particleFlow δ σ t (fun i => Z (π i)) = fun i => particleFlow δ σ t Z (π i))
```

### particleLaw_density

Nonvacuity / order: S4 data and N=1; all t,Z after datum.

```lean
theorem particleLaw_density {N : ℕ} (hN : 1 ≤ N) {δ σ T pad C c : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f) :
    DensityVersion δ σ f N
```

### referenceFlow_exists

Nonvacuity / order: S4 datum; flow constructed on padded window.

```lean
theorem referenceFlow_exists {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ ∧
      ∀ s ∈ paddedWindow T pad, ∀ t ∈ paddedWindow T pad,
      MeasurePreserving (φ s t) volume volume ∧
      (CoulombCutoff.initialMeasure (f t)).map (φ s t) =
        CoulombCutoff.initialMeasure (f s)
```

### core_inner_derivative

Nonvacuity / order: ε=1,0<‖x‖<1,σ=1/2; exact.

```lean
theorem core_inner_derivative {ε σ : ℝ} (hε : 0 < ε) (x : Pos)
    (hx : 0 < ‖x‖) (hxε : ‖x‖ < ε) :
    DifferentiableAt ℝ (coreForce ε σ) x ∧
      ∀ v : Pos, fderiv ℝ (coreForce ε σ) x v =
      (ε^(-3:ℝ)*(‖x‖/ε)^(-σ)) •
        (v - (σ * inner ℝ x v / ‖x‖^2) • x)
```

### core_outer_derivative

Nonvacuity / order: ε=1,‖x‖=2; exact.

```lean
theorem core_outer_derivative {ε σ : ℝ} (hε : 0 < ε) (x : Pos) (hx : ε < ‖x‖) :
    DifferentiableAt ℝ (coreForce ε σ) x ∧
      ∀ v : Pos, fderiv ℝ (coreForce ε σ) x v =
      (‖x‖^(-3:ℝ)) • (v - (3 * inner ℝ x v / ‖x‖^2) • x)
```

### coreForce_odd

Nonvacuity / order: Any ε,σ and x=0; no constants.

```lean
theorem coreForce_odd (ε σ : ℝ) (x : Pos) :
    coreForce ε σ (-x) = -coreForce ε σ x
```

### safeWindow_aeeventually

Nonvacuity / order: N=1 safe for all cutoffs; N,δ,σ,m before eventual index.

```lean
theorem safeWindow_aeeventually {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (m : ℕ) :
    ∀ᵐ Z ∂(volume : Measure (Config N)),
      ∃ n₀ : ℕ, ∀ n ≥ n₀, safeWindow δ σ m n Z
```

### particleFlow_eventually

Nonvacuity / order: N=1 regularizations coincide; N,δ,σ,m before configuration-dependent index.

```lean
theorem particleFlow_eventually {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (m : ℕ) :
    ∀ᵐ Z ∂(volume : Measure (Config N)),
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc (-(m:ℝ)) m,
        regularFlow (coreRadius δ N) σ (etaSequence δ N n) t Z =
          particleFlow δ σ t Z
```
