# BLUEPRINT DYNKIN: the probability space, independence of increments, mesh Dynkin formulas

CORRECTED (after the coordinator's review): six degenerate-case fixes, see section 4 at the end.

Status: blueprint (statements elaborated, all proofs `sorry`, file `scratch/blueprint/Dynkin.lean`, compiles).
Every statement below is copied verbatim from that file (generated, not retyped). Names of Mathlib
lemmas were confirmed by `#check` in `scratch/blueprint/Names1.lean`. Binding decisions used:
P1 (no stochastic integral, mesh Dynkin; the clock factor is KEPT), C3 (`W`, `Measure.pi`), C4.
Suggested modules (all under `VPFPChaos/Infra/Dynkin/`): `Space.lean` (D0-D2), `Moments.lean` (D3),
`Taylor.lean` (D5), `Hitting.lean` (D6), `Stopped.lean` (D7-D8), `Formula.lean` (D9-D10),
`Clock.lean`, `Glue.lean` (D11). D4 (Brownian maximal bound) goes to `Infra/Wiener/MaxBound.lean`,
shared with HIERARCHY (velocity mesh) and GIRSANOV (none).

## 0. Design (what is decided here)

1. **Space.** `Samp U N := U × (Fin N → C(ℝ≥0, Pos))`, measure `Pr ν W := ν.prod (Measure.pi fun _ => W)`.
   `U` is ANY measurable space carrying the initial data and all marks (clock `e`, frame variables
   `Y, B₀`); `ν` is their joint law, an arbitrary probability measure (in HIERARCHY
   `ν = law(initial configuration after discard...) ⊗ Exp(1) ⊗ unif ⊗ unif`; no product structure is
   needed in DYNKIN). The three-dimensional noise of particle `i` is the coordinate `p.2 i`.
2. **Filtration** `filt t = comap (past t)` with `past t (u,w) = (u, stopped paths at t)`: it contains
   `u` already at `t = 0` (so marks and initial data are `ℱ₀`-measurable, as the paper needs "the filtration
   including the independent threshold at time zero", L707-L716), it is NOT completed (all hypotheses
   are pathwise, so no null-set bookkeeping; the equations are required a.e. only because `w 0 = 0`
   holds a.e.).
3. **Process interface** `StoppedSys`: the first `k ≤ N` particles of an `N`-particle system FROZEN at a
   stopping time `ζ : Samp → ℝ≥0∞`, with a drift `b` adapted, bounded by `C`, continuous on `[0,ζ)`, depending on
   ALL `N` particles (only adaptedness is used), and velocities bounded by `M` on `[0,ζ)`. These bounds are the
   paper's "bounded for fixed N before the stopping time": `|F_i| ≤ C_K/r_*²` since `r_ij ≥ r_*` before `ζ`
   and `|V_i| ≤ M√L + 1` (stop at `|V_i| ≥ M√L`, plus the frame shift `|B₀| ≤ 1`).
   `Z` is already stopped (`frozen`), so no process beyond `ζ` is needed, which is important: the true
   singular system does not exist beyond the lifetime, and the regularised system of D11 is only used to
   BUILD `Z` (it is the paper's "smooth extension below r_*", L365).
4. **Test functions** `IsC3b ψ K`: `ψ ∈ C³` with `ψ` and its derivatives of order 1,2,3 bounded by `K`
   (compactly supported mollifier kernels, `Φ` of Lemma angular modified inside `r < r_*/2`, periodic
   functions on the torus all qualify; no support condition: velocities are bounded by `M` before `ζ`).
5. **Killing**: `KillRate ζ c Cc A`: `c ≥ 0` bounded, jointly measurable, `A = ∫₀^· 1_{u<ζ} c` adapted. `c` need NOT be
   continuous (`W_N` contains the indicator `1_{r_ij ≤ R}`). The paper's exponential threshold is a mark
   `e ~ Exp(1)`; Lemma D10 (`clock_survival`) converts `E[Ψ 1_{a_t<e}] = E[Ψ e^{-a_t}]`, so DYNKIN works with
   the factor `e^{-A}` only. This is decision P1: factor and `-W_k g_k` are kept; the part `W_N - W_k ≥ 0` is
   dropped only at the very end, in `dynkin_marginal` (hypothesis `c' ≤ c`).
6. **Where the stopping time enters.** `ζ` is a stopping time of `filt`; stops of the paper are hitting
   times of CLOSED sets by a continuous adapted process (D6), the sets may depend on the marks (original
   velocities `V = V' - B₀`). The mesh proof handles the step that contains `ζ` pathwise (D8e); this needs
   only an integrable bound on the Brownian oscillation (D4), no optional stopping theorem.
7. **Deviation from PLAN.md 4.2**: no `Dyn1` for unstopped processes and no regularised stopped test
   function; one theorem (`dynkin_killed`) covers stopped + killed + `k` of `N`. `Dyn3` (sub-Dynkin for
   surviving mass) is `dynkin_surviving`/`dynkin_marginal`.

## 1. Lemmas in proof order

### D0. Definitions and elementary measurability (`Space.lean`, ~100 lines)
```lean
/-- Initial data and marks `u : U`, and the noise paths of `N` particles. -/
abbrev Samp (U : Type*) (N : ℕ) : Type _ := U × (Fin N → C(ℝ≥0, Pos))

```
```lean
/-- The path stopped at time `t`. -/
noncomputable def stopPath (t : ℝ≥0) (w : C(ℝ≥0, Pos)) : C(ℝ≥0, Pos) :=
  ⟨fun s => w (min s t), w.continuous.comp (continuous_id.min continuous_const)⟩

```
```lean
/-- The past at time `t`: initial data and marks, and the stopped noise paths. -/
noncomputable def past {U : Type*} {N : ℕ} (t : ℝ≥0) (p : Samp U N) : Samp U N :=
  (p.1, fun i => stopPath t (p.2 i))

```
```lean
/-- The filtration `ℱ_t = σ(u, w_s : s ≤ t)` (no completion). -/
noncomputable def filt {U : Type*} [MeasurableSpace U] {N : ℕ} (t : ℝ≥0) : MeasurableSpace (Samp U N) :=
  MeasurableSpace.comap (past t) inferInstance

```
```lean
/-- Stopping time: `{ζ ≤ t} ∈ ℱ_t`, with values in `[0,∞]`. -/
def IsStopTime {U : Type*} [MeasurableSpace U] {N : ℕ} (ζ : Samp U N → ℝ≥0∞) : Prop :=
  ∀ t : ℝ≥0, MeasurableSet[filt t] {p | ζ p ≤ (t : ℝ≥0∞)}

```
```lean
/-- The probability space: `ν` (law of initial data and marks) times `W^{⊗N}`. -/
noncomputable abbrev Pr {U : Type*} [MeasurableSpace U] {N : ℕ} (ν : Measure U)
    (W : Measure C(ℝ≥0, Pos)) : Measure (Samp U N) :=
  ν.prod (Measure.pi fun _ : Fin N => W)

```
```lean
/-- The noise increment `w_i(t+h) - w_i(t)` of all particles. -/
def incr {U : Type*} {N : ℕ} (t h : ℝ≥0) (p : Samp U N) : Fin N → Pos :=
  fun i => p.2 i (t + h) - p.2 i t

```
Lemmas (statements in the scratch file, lines `measurable_stopPath` ... `measurable_filt_noise`):
`measurable_stopPath`, `measurable_past`, `filt_mono`, `filt_le`, `measurable_incr`,
`measurable_filt_fst`, `measurable_filt_noise`.
Proof sketch (each 3-10 lines). `Measurable (stopPath t)`: `ContinuousMap.measurable_iff_eval` (confirmed:
`ContinuousMap.measurable_iff_eval`; the Borel `σ`-algebra of `C(ℝ≥0,Pos)` is the evaluation `σ`-algebra) reduces to
`w ↦ w (min s t)`, which is `ContinuousMap.measurable_eval`. `past`: `Measurable.prodMk` and `measurable_pi_iff`.
`filt_mono`: for `s ≤ t`, `stopPath s ∘ stopPath t = stopPath s` (funext, `min_assoc`/`min_eq_left`), hence
`past s = (past s) ∘ (past t)` and `comap (past s) ≤ comap (past t)` by `MeasurableSpace.comap_comp`/
`comap_mono`. `filt_le`: `(measurable_past t).comap_le`. `measurable_filt_noise`: `w i s = (eval s ∘ eval i)(stopPath t (w i))`
because `min s t = s`.
Mathlib: `ContinuousMap.measurable_iff_eval`, `ContinuousMap.measurable_eval`, `MeasurableSpace.comap_comp`,
`Measurable.comap_le`. Dependencies: none.

### D1. Block independence (`Space.lean`, ~80 lines)
```lean
theorem indepFun_block {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Type*} [Fintype A] {α β : A → Type*} [∀ a, MeasurableSpace (α a)]
    [∀ a, MeasurableSpace (β a)] {f : ∀ a, Ω → α a} {g : ∀ a, Ω → β a}
    (hf : ∀ a, Measurable (f a)) (hg : ∀ a, Measurable (g a))
    (hpair : iIndepFun (fun a ω => (f a ω, g a ω)) P) (hwithin : ∀ a, IndepFun (f a) (g a) P) :
    IndepFun (fun ω a => f a ω) (fun ω a => g a ω) P := by sorry
```
Proof. Both families are measurable. Law of `ω ↦ (a ↦ (f a ω, g a ω))` is `Measure.pi (fun a => (P.map (fun ω => (f a ω, g a ω))))`
by `iIndepFun.map_fun_eq_pi_map` (hypothesis `hpair`); each factor is `(P.map (f a)).prod (P.map (g a))` by
`indepFun_iff_map_prod_eq_prod_map_map` (hypothesis `hwithin`). Push forward by the measurable equivalence
`MeasurableEquiv.arrowProdEquivProdArrow`: `MeasureTheory.measurePreserving_arrowProdEquivProdArrow` maps
`pi (μ_a.prod ν_a)` to `(pi μ).prod (pi ν)`. The result is the product of the two marginals, which are
`pi (P.map (f a))`, `pi (P.map (g a))` (marginals of a product of probability measures, `Measure.map_fst_prod`),
so `indepFun_iff_map_prod_eq_prod_map_map` gives the claim.
Mathlib (confirmed): `ProbabilityTheory.iIndepFun.map_fun_eq_pi_map`, `ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map`,
`MeasureTheory.measurePreserving_arrowProdEquivProdArrow`. Dependencies: none.

### D2. The future increment is independent of the past (`Space.lean`, 120-150 lines)
```lean
theorem indep_incr {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (t h : ℝ≥0) :
    Indep (filt (U := U) (N := N) t) (MeasurableSpace.comap (incr t h) inferInstance)
      (Pr ν W) := by sorry
```
Corollary (integral form used everywhere; prove it as `integral_mul_incr` right after): for `G` `filt t`-measurable
and bounded and `H` measurable bounded, `∫ G * H(incr t h) = (∫ G) (∫ H(incr t h))`; proof: `Indep.mono` to
get `IndepFun G (incr t h)`, then `IndepFun.integral_fun_comp_mul_comp`/`IndepFun.integral_mul_eq_mul_integral`
(confirmed `IndepFun.integral_mul_eq_mul_integral`; also `Indep.setIntegral_eq_smul` for indicators).
Proof of `indep_incr` in four steps.
(a) One coordinate. For `j : Fin 3` the process `coordProc j` is `IsPreBrownianReal` under `W`
(`(hW.isBrownianReal_coord j).toIsPreBrownianReal`); `IsPreBrownianReal.indepFun_shift t` says
`(s ↦ B (t+s) - B t) ⟂ (s : Iic t ↦ B s)` under `W`.
(b) One particle, three coordinates (D1 with `A = Fin 3`). Pairs (shift_j, restriction_j) are functions of the `j`-th coordinate
process, and these are `iIndepFun` (`hW.iIndepFun_coord`, `iIndepFun.comp`), so `hpair` holds; `hwithin` is (a).
D1 gives `(shift_j)_j ⟂ (restr_j)_j` under `W`; `incr`-vector of one particle is a measurable function of the first and
`stopPath t w` a measurable function of the second (reconstruction `stopPath t w s = w (min s t)`), `IndepFun.comp`.
(c) Across particles under `Measure.pi`: pairs `(incr_i, stopPath t (w i))` are `iIndepFun` by `iIndepFun_pi` (confirmed) + `comp`,
`hwithin` is (b): D1 with `A = Fin N`.
(d) The data `u` (D1 is not needed): on the product `ν.prod (pi W)` with `S ⟂ T` under the second factor, `S∘snd ⟂ (fst, T∘snd)`:
compute `map (S∘snd, (fst, T∘snd)) = (law S) ⊗ (ν ⊗ law T)` from `(ν ⊗ (law S ⊗ law T))` via
`MeasureTheory.measurePreserving_prodAssoc` and `Measure.prod_comm` (confirmed names). Then `Indep (comap incr) (comap (past t))` and
`filt t = comap (past t)` gives the statement (symmetric `Indep.symm`).
Dependencies: D0, D1. This is the only lemma that uses the Wiener structure beyond the law of one increment.

### D3. The law of the increment and its moments (`Moments.lean`, ~120 lines)
```lean
/-- The centred Gaussian of covariance `h·I` on `ℝ³`. -/
noncomputable def gaussPos (h : ℝ≥0) : Measure Pos :=
  (stdGaussian Pos).map (fun x => Real.sqrt h • x)

```
```lean
theorem law_incr {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (t h : ℝ≥0) :
    (Pr (N := N) ν W).map (incr t h) = Measure.pi (fun _ : Fin N => gaussPos h) := by sorry
```
```lean
theorem integral_mul_incr_inner {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (t h : ℝ≥0) (i : Fin N) (c : Pos) {G : Samp U N → ℝ}
    (hG : Measurable[filt t] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * inner ℝ c (incr t h p i) ∂(Pr ν W) = 0 := by sorry
```
```lean
theorem integral_mul_incr_inner_mul {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t h : ℝ≥0) (i j : Fin N) (c c' : Pos)
    {G : Samp U N → ℝ} (hG : Measurable[filt t] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (inner ℝ c (incr t h p i) * inner ℝ c' (incr t h p j)) ∂(Pr ν W)
      = (h : ℝ) * (if i = j then inner ℝ c c' else 0) * ∫ p, G p ∂(Pr ν W) := by sorry
```
```lean
theorem integral_norm_incr_rpow {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (t h : ℝ≥0) (i : Fin N) (q : ℝ)
    (hq : 0 ≤ q) :
    ∫ p, ‖incr t h p i‖ ^ q ∂(Pr ν W)
      = (h : ℝ) ^ (q / 2) * ∫ x, ‖x‖ ^ q ∂(stdGaussian Pos) := by sorry
```
Proof. `law_incr`: map of `Pr` to the noise factor is `pi W`; `incr` is `i ↦ (eval (t+h) - eval t)(w i)`; under `W` the three coordinates
`B_j(t+h) - B_j(t)` are independent (`hW.iIndepFun_coord`, `iIndepFun.comp`) each with law `gaussianReal 0 h`
(`IsPreBrownianReal.hasLaw_sub`: law of `B_t - B_s` is `gaussianReal 0 (t-s)` with `t-s` as `NNReal`; here `(t+h) - t = h`), so the law of the vector is
`Measure.pi (fun _ : Fin 3 => gaussianReal 0 h)` pushed by `toLp`, which equals `gaussPos h` because
`stdGaussian Pos` is that push-forward for `h = 1` (`map_pi_eq_stdGaussian`, confirmed) and `gaussianReal 0 h = (gaussianReal 0 1).map (√h * ·)`
(`gaussianReal_map_const_mul`, confirmed). Across particles `iIndepFun_pi`/`Measure.pi_map`.
`integral_mul_incr_inner(_mul)`: by D2, `∫ G * H(incr) = ∫ G * ∫ H`; take `H = ⟪c, incr i⟫` (`integral_id_stdGaussian`, symmetry of the Gaussian, mean 0) and
`H = ⟪c,incr i⟫⟪c',incr j⟫` (for `i ≠ j` the factors are independent of mean 0; for `i = j` `∫⟪c,x⟫⟪c',x⟫ d(stdGaussian) = ⟪c,c'⟫`
by `covarianceBilin_stdGaussian`/`variance_dual_stdGaussian`, scaling `h`). Boundedness of `G` and integrability of `H` (`IsGaussian.memLp_id`, confirmed
`ProbabilityTheory.IsGaussian.memLp_id`) give the product integrability needed by `IndepFun.integral_mul_eq_mul_integral`.
`integral_norm_incr_rpow`: change of variables `x = √h y` in `law_incr`, `integral_map`, `IsGaussian.memLp_id` for finiteness.
Dependencies: D2. These are the only Gaussian facts used by D8.

### D4. Brownian maximal bound (`Infra/Wiener/MaxBound.lean`, 250-350 lines; shared with HIERARCHY)
```lean
/-- `sup_{a ≤ u ≤ a+h} ‖w u - w a‖`. -/
noncomputable def oscSup (a h : ℝ≥0) (w : C(ℝ≥0, Pos)) : ℝ :=
  ⨆ u : Set.Icc a (a + h), ‖w u - w a‖

```
```lean
theorem measurable_oscSup (a h : ℝ≥0) : Measurable (oscSup a h) := by sorry
```
```lean
theorem wiener_osc_tail {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a h : ℝ≥0) (r : ℝ), 0 < h → 0 < r →
      W {w | r ≤ oscSup a h w} ≤ ENNReal.ofReal (C * Real.exp (-(r ^ 2) / (C * h))) := by sorry
```
```lean
theorem wiener_osc_moment {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W) (q : ℝ)
    (hq : 1 ≤ q) :
    ∃ Kq : ℝ, 0 ≤ Kq ∧ ∀ a h : ℝ≥0, ∫ w, oscSup a h w ^ q ∂W ≤ Kq * (h : ℝ) ^ (q / 2) := by sorry
```
Proof. `measurable_oscSup`: by continuity the supremum equals the supremum over the countable dense set of rational points of
`[a, a+h]` together with `a+h`; `Measurable.iSup`/`measurable_iSup` and `ContinuousMap.measurable_eval`.
`wiener_osc_tail`: reduce to one real coordinate `B` (`‖x‖ ≤ ∑_j |x_j|`, union bound, factor `3`). For a real Brownian motion and `λ > 0`,
`M_k = exp(λ (B_{a+kh/2^m} - B_a))` is a nonnegative submartingale for the discrete filtration `σ(B_u : u ≤ a + kh/2^m)` with
`E M_k = exp(λ² (kh/2^m)/2)`; `MeasureTheory.maximal_ineq` (confirmed) gives
`P(max_k B ≥ r) ≤ e^{-λ r} E M_{2^m} = exp(-λ r + λ²h/2)`; take `λ = r/h`, get `exp(-r²/(2h))`; the same for `-B`.
Let `m → ∞` (monotone union of the events `{max over dyadic points > r - ε}`; continuity of paths gives the supremum over `[a,a+h]`).
`wiener_osc_moment`: layer-cake from the tail, `∫ X^q = ∫₀^∞ q r^{q-1} P(X ≥ r) dr` (`MeasureTheory.lintegral_rpow_eq_lintegral_meas_le_mul`,
or `integral_eq_lintegral_of_nonneg_ae` and the Gaussian integral `integral_gaussian`); the scaling `r = √h s` gives `K_q h^{q/2}`.
Dependencies: D0 (only for the submartingale filtration one can use the elementary `Filtration ℕ` of the discrete times; independence of the increments
from `IsPreBrownianReal.indepFun_shift`/`hasIndepIncrements`). Used in: D8e below (`q = 2`), HIERARCHY H8 (velocity exits), where the tail form is used.

### D5. Taylor and the Laplacian as a sum of second derivatives (`Taylor.lean`, ~100 lines)
```lean
/-- `C^3` test function on `k` particles with bounds `K` on `ψ` and on its derivatives. -/
structure IsC3b {k : ℕ} (ψ : (Fin k → Phase) → ℝ) (K : ℝ) : Prop where
  contDiff : ContDiff ℝ 3 ψ
  bound0 : ∀ z, |ψ z| ≤ K
  bound1 : ∀ z, ‖fderiv ℝ ψ z‖ ≤ K
  bound2 : ∀ z, ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ K
  bound3 : ∀ z, ‖iteratedFDeriv ℝ 3 ψ z‖ ≤ K
```
```lean
/-- Pairs of position and velocity increments, as an element of the configuration space. -/
def lift {k : ℕ} (a b : Fin k → Pos) : Fin k → Phase := fun i => (a i, b i)

```
```lean
theorem taylor2 {k : ℕ} {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K)
    (z Δ : Fin k → Phase) :
    |ψ (z + Δ) - ψ z - fderiv ℝ ψ z Δ - (1 / 2) * iteratedFDeriv ℝ 2 ψ z ![Δ, Δ]|
      ≤ K / 6 * ‖Δ‖ ^ 3 := by sorry
```
```lean
/-- The generator of the `k`-particle subsystem with drift `β`:
`∑_i v_i·∇_{x_i}ψ + β_i·∇_{v_i}ψ + σ Δ_{v_i}ψ`. For `k = N`, `β = force I N z` this is
`configGen`. -/
noncomputable def genK {k : ℕ} (σ : ℝ) (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase)
    (β : Fin k → Pos) : ℝ :=
  ∑ i : Fin k,
    (inner ℝ (z i).2 (gradient (fun x => ψ (Function.update z i (x, (z i).2))) (z i).1)
      + inner ℝ (β i)
          (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)
      + σ * Laplacian.laplacian (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)

```
```lean
theorem genK_eq_configGen (I : Interaction) {N : ℕ} (ψ : Config N → ℝ) (z : Config N) :
    genK I.σ ψ z (force I N z) = configGen I N ψ z := rfl

```
```lean
/-- The quadratic part of the Taylor polynomial is the Laplacian in the velocities. -/
theorem sum_hessian_basis {k : ℕ} {ψ : (Fin k → Phase) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (z : Fin k → Phase) :
    ∑ i : Fin k, Laplacian.laplacian (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2
      = ∑ i : Fin k, ∑ a : Fin 3,
          iteratedFDeriv ℝ 2 ψ z
            ![lift 0 (Pi.single i (EuclideanSpace.single a 1)),
              lift 0 (Pi.single i (EuclideanSpace.single a 1))] := by sorry
```
```lean
/-- The generator is affine in the drift. -/
theorem genK_split {k : ℕ} (σ : ℝ) {ψ : (Fin k → Phase) → ℝ} (z : Fin k → Phase)
    (β : Fin k → Pos) :
    genK σ ψ z β = genK σ ψ z 0 + ∑ i : Fin k,
      inner ℝ (β i) (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2) := by
  sorry
```
Proof of `taylor2`. Put `φ(τ) = ψ(z + τΔ)`, `C³` on `ℝ`, `φ'(0) = ψ'(z)Δ`, `φ''(0) = ψ''(z)[Δ,Δ]`, `|φ'''| ≤ K ‖Δ‖³`
(`iteratedFDeriv` of a composition with an affine map, `ContinuousMultilinearMap.le_opNorm`); apply
`taylor_mean_remainder_lagrange` (confirmed) with `n = 2`, `x₀ = 0`, `x = 1`: remainder `φ'''(ξ)/3!`. Convert `iteratedDeriv`
to `iteratedFDeriv` by `iteratedDeriv_eq_iteratedFDeriv`. (Alternative: `taylor_integral_remainder`, confirmed.)
`sum_hessian_basis`: `Laplacian.laplacian_eq_iteratedFDeriv_orthonormalBasis` (confirmed) with the standard basis
of `Pos = EuclideanSpace ℝ (Fin 3)` (`EuclideanSpace.basisFun`), then `iteratedFDeriv` of the restriction to the slice `v ↦ ψ (update z i (x,v))`
equals `iteratedFDeriv ℝ 2 ψ z` applied to `lift 0 (Pi.single i ·)` (chain rule for `Function.update`, `iteratedFDeriv_comp_right`-type lemma
for a continuous affine map; ~40 lines). `genK_split`: linearity of `inner` in `β`. `genK_eq_configGen` is `rfl` (already compiled).
Dependencies: none. 

### D6. Hitting times of closed sets are stopping times (`Hitting.lean`, ~120 lines)
```lean
theorem isStopTime_hitting {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (Zc : ℝ≥0 → Samp U N → E) (hZ : ∀ t, Measurable[filt t] (Zc t))
    (hcont : ∀ p, Continuous fun t => Zc t p) (S : U → Set E) (hS : ∀ u, IsClosed (S u))
    (hmeas : ∀ z : E, Measurable fun u => Metric.infEDist z (S u)) :
    IsStopTime (fun p : Samp U N => ⨅ (t : ℝ≥0) (_ : Zc t p ∈ S p.1), (t : ℝ≥0∞)) := by sorry
```
Proof. `Zc t` is `filt t`-measurable and `filt` is increasing, so `p ↦ infEDist (Zc q p) (S p.1)` (value in `ℝ≥0∞`, equal to `⊤` exactly when `S p.1 = ∅`, so empty sets are harmless) is `filt q`-measurable for each `q`:
it is `infEDist` of a `filt q`-measurable point to a set depending on the `filt 0`-measurable `p.1` (Carathéodory: continuous in the point (`Metric.continuous_infEDist`, confirmed), measurable in `u` by `hmeas`; use `measurable_uncurry_of_continuous_of_measurable`). Claim `{ζ ≤ t} = ⋂_n ⋃_{q ∈ ℚ≥0 ∩ [0,t] ∪ {t}} {infEDist(Zc q, S) < 1/(n+1)}`. `⊆`: if `Zc u ∈ S`, `u ≤ t`, continuity gives
rational `q` near `u` with small distance (note: `ζ ≤ t` means that the infimum over hitting times is `≤ t`; closedness of `S` and continuity make the infimum attained: the set `{t | Zc t p ∈ S}`
is closed, so `ζ ∈` it when finite). `⊇`: if for all `n` there is `q_n ∈ [0,t]` with distance `< 1/n`, a cluster point `u ∈ [0,t]` has `infEDist = 0`, so `Zc u ∈ S` (`Metric.mem_iff_infEDist_zero_of_closed`, confirmed).
Mathlib: `Metric.infEDist`, `Metric.mem_iff_infEDist_zero_of_closed`, `Metric.continuous_infEDist`, `isCompact_Icc`. All the `infDist/<1/n` above read `infEDist < 1/(n+1)` in `ℝ≥0∞`. The set `S` of the paper's stops (`r_ij ≤ r_*`, `|V_i| ≥ M√L`,
`Q_i ≥ A`, two neighbours within `R`) is a finite union of sets `{φ ≥ 0}` with `φ` continuous in the configuration, so closed.
For the original velocity stop take `S u = {z | ∃ i, M√L ≤ ‖(z i).2 - B₀(u)‖}`, `B₀` the frame mark.
Dependencies: D0.

### D7. Stopped systems, killing, mesh (`Stopped.lean`, ~100 lines of definitions + Riemann lemma 60 lines)
```lean
/-- `u` (a real time) is strictly before the stopping time. -/
def live (ζ : ℝ≥0∞) (u : ℝ) : Prop := (u.toNNReal : ℝ≥0∞) < ζ

```
```lean
/-- Stopped time `t ∧ ζ`, as a non-negative real. -/
noncomputable def stopT (ζ : ℝ≥0∞) (t : ℝ≥0) : ℝ≥0 := (min (t : ℝ≥0∞) ζ).toNNReal

```
```lean
open Classical in
/-- A `k`-particle subsystem of an `N`-particle system, frozen at the stopping time `ζ`, with
drift `b` bounded by `C` and velocities bounded by `M` before `ζ`. The drift may depend on all
`N` particles (it is only required to be adapted). -/
structure StoppedSys {k N : ℕ} (hk : k ≤ N) (σ : ℝ) (ν : Measure U) (W : Measure C(ℝ≥0, Pos))
    (ζ : Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Fin k → Phase)
    (b : ℝ≥0 → Samp U N → Fin k → Pos) (C M : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  M_nonneg : 0 ≤ M
  stop : IsStopTime ζ
  adapted : ∀ t, Measurable[filt t] (Z t)
  cont : ∀ p, Continuous fun t => Z t p
  frozen : ∀ p (t : ℝ≥0), ζ p ≤ (t : ℝ≥0∞) → Z t p = Z (ζ p).toNNReal p
  b_meas : Measurable fun q : ℝ≥0 × Samp U N => b q.1 q.2
  b_adapted : ∀ t, Measurable[filt t] (b t)
  b_cont : ∀ p (s : ℝ≥0), (s : ℝ≥0∞) < ζ p → ContinuousAt (fun u => b u p) s
  b_bdd : ∀ p (s : ℝ≥0) i, (s : ℝ≥0∞) < ζ p → ‖b s p i‖ ≤ C
  v_bdd : ∀ p (s : ℝ≥0) i, (s : ℝ≥0∞) < ζ p → ‖(Z s p i).2‖ ≤ M
  position : ∀ᵐ p ∂(Pr ν W), ∀ (t : ℝ≥0) (i : Fin k), (Z t p i).1 = (Z 0 p i).1 +
    ∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then (Z u.toNNReal p i).2 else 0)
  velocity : ∀ᵐ p ∂(Pr ν W), ∀ (t : ℝ≥0) (i : Fin k), (Z t p i).2 = (Z 0 p i).2 +
    (∫ u in (0 : ℝ)..(t : ℝ), (if live (ζ p) u then b u.toNNReal p i else 0)) +
    Real.sqrt (2 * σ) • (p.2 (Fin.castLE hk i) (stopT (ζ p) t) - p.2 (Fin.castLE hk i) 0)
```
```lean
open Classical in
/-- A killing rate `c ≥ 0` (bounded, progressively measurable) with its stopped integral `A`. -/
structure KillRate {N : ℕ} (ζ : Samp U N → ℝ≥0∞) (c : ℝ≥0 → Samp U N → ℝ) (Cc : ℝ)
    (A : ℝ≥0 → Samp U N → ℝ) : Prop where
  nonneg : ∀ u p, 0 ≤ c u p
  bdd : ∀ u p, c u p ≤ Cc
  meas : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2
  A_def : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ),
    (if live (ζ p) u then c u.toNNReal p else 0)
  A_adapted : ∀ t, Measurable[filt t] (A t)
```
```lean
/-- Mesh points `t_m = s + m (t - s) / n`. -/
noncomputable def mesh (s t : ℝ≥0) (n m : ℕ) : ℝ≥0 := s + (t - s) * m / n

```
```lean
/-- Riemann lemma: for `f` bounded, measurable on `[s,t]` and continuous except at one point,
`∫ f(⌊u⌋_n) du → ∫ f(u) du` as `n → ∞`, where `⌊u⌋_n` is the left mesh point. -/
theorem tendsto_riemann_mesh (s t : ℝ≥0) (hst : s ≤ t) (f : ℝ → ℝ) (hf : Measurable f) {B : ℝ}
    (hB : ∀ u, |f u| ≤ B) (u0 : ℝ) (hcont : ∀ u, u ≠ u0 → ContinuousAt f u) :
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n,
      ((t - s : ℝ≥0) / n : ℝ) * f (mesh s t n m)) atTop (𝓝 (∫ u in (s : ℝ)..(t : ℝ), f u)) := by
  sorry
```
Proof of `tendsto_riemann_mesh` (not used for `genK` if one prefers D9 directly; kept as a stand-alone lemma): the sum is `∫_s^t f(⌊u⌋_n) du` where
`⌊u⌋_n` is the left mesh point (`intervalIntegral.sum_integral_adjacent_intervals`, piecewise constant integrand); `f(⌊u⌋_n) → f(u)` for `u ≠ u0` by `|⌊u⌋_n - u| ≤ (t-s)/n`
and continuity; dominated convergence (`intervalIntegral.tendsto_integral_filter_of_dominated_convergence`, confirmed). Both `mesh_last` and `tendsto_riemann_mesh` carry the hypothesis `s ≤ t` (subtraction in `ℝ≥0` is truncated). Also
`mesh_zero`, `mesh_last`, `mesh_step` (arithmetic in `ℝ≥0`, `NNReal.coe_*`, `field_simp`).
Dependencies: D0.

### D8. The one-step estimates (`Stopped.lean`, five lemmas of 60-150 lines)
Notation: `t_m = mesh s t n m`, `h = (t-s)/n`, `A_m = {t_m < ζ}`. The definitions below are given in the scratch file.
```lean
/-- The Gaussian noise vector of the step `[r, r+h]` for the first `k` particles. -/
noncomputable def noiseVec (r h : ℝ≥0) (p : Samp U N) : Fin k → Pos :=
  fun i => Real.sqrt (2 * σ) • incr r h p (Fin.castLE hk i)

```
```lean
/-- The ideal step polynomial: first order in the frozen drift, second order in the noise. -/
noncomputable def stepPoly (ψ : (Fin k → Phase) → ℝ) (z : Fin k → Phase) (β : Fin k → Pos)
    (h : ℝ) (Wn : Fin k → Pos) : ℝ :=
  fderiv ℝ ψ z (lift (fun i => h • (z i).2) (fun i => h • β i + Wn i))
    + (1 / 2) * iteratedFDeriv ℝ 2 ψ z ![lift 0 Wn, lift 0 Wn]

```
```lean
/-- The one-step remainder `ρ_m`: increment of `ψ(Z)` minus the step polynomial on `{t_m < ζ}`. -/
noncomputable def stepRem (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : ℝ :=
  ψ (Z (mesh s t n (m + 1)) p) - ψ (Z (mesh s t n m) p)
    - (if ((mesh s t n m : ℝ≥0) : ℝ≥0∞) < ζ p then
        stepPoly ψ (Z (mesh s t n m) p) (b (mesh s t n m) p) (((t - s : ℝ≥0) / n : ℝ≥0) : ℝ)
          (noiseVec hk σ (mesh s t n m) ((t - s) / n) p) else 0)

```
```lean
/-- First-order Riemann defect on a full step: `Dψ(Z_m)[(∫(V_u-V_m), ∫(b_u-b_m))]`. -/
noncomputable def riemann1 (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : ℝ :=
  fderiv ℝ ψ (Z (mesh s t n m) p)
    (lift (fun i => ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
              ((Z u.toNNReal p i).2 - (Z (mesh s t n m) p i).2))
          (fun i => ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ),
              (b u.toNNReal p i - b (mesh s t n m) p i)))

```
```lean
/-- Taylor remainder on a step. -/
noncomputable def remT (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : ℝ :=
  ψ (Z (mesh s t n m) p + (Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p)) - ψ (Z (mesh s t n m) p)
    - fderiv ℝ ψ (Z (mesh s t n m) p) (Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p)
    - (1 / 2) * iteratedFDeriv ℝ 2 ψ (Z (mesh s t n m) p)
        ![Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p,
          Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p]

```
```lean
/-- Quadratic mismatch on a step: the true increment against the pure noise increment. -/
noncomputable def remQ (s t : ℝ≥0) (n m : ℕ) (p : Samp U N) : ℝ :=
  (1 / 2) * (iteratedFDeriv ℝ 2 ψ (Z (mesh s t n m) p)
        ![Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p,
          Z (mesh s t n (m + 1)) p - Z (mesh s t n m) p]
    - iteratedFDeriv ℝ 2 ψ (Z (mesh s t n m) p)
        ![lift 0 (noiseVec hk σ (mesh s t n m) ((t - s) / n) p),
          lift 0 (noiseVec hk σ (mesh s t n m) ((t - s) / n) p)])

```
**D8a (exact).**
```lean
/-- D8a (exact): the expectation of the step polynomial is `h` times the generator. -/
theorem integral_stepPoly (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hψ : IsC3b ψ K) (r h : ℝ≥0) {G : Samp U N → ℝ} (hG : Measurable[filt r] G) {B : ℝ}
    (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (if (r : ℝ≥0∞) < ζ p then
        stepPoly ψ (Z r p) (b r p) (h : ℝ) (noiseVec hk σ r h p) else 0) ∂(Pr ν W)
      = (h : ℝ) * ∫ p, G p * (if (r : ℝ≥0∞) < ζ p then genK σ ψ (Z r p) (b r p) else 0)
        ∂(Pr ν W) := by sorry
```
Proof. `G 1_{A_r}` and the coefficients `∂_{v_i^a}ψ(Z_r)`, `∂²_{v_i^a v_j^b}ψ(Z_r)`, `v_i·∇_{x_i}ψ(Z_r)`, `b_r` are `filt r`-measurable (hypotheses `adapted`, `b_adapted`,
`stop`: `{r < ζ} = {ζ ≤ r}ᶜ`). Expand the first order term `Dψ(Z)[(hV, hb + W)] = h Dψ(Z)[(V,b)] + ∑_{i,a} ∂_{v_i^a}ψ(Z) √(2σ) incr_{i,a}`, and the second order term in the basis
(`sum_hessian_basis` and bilinearity). `integral_mul_incr_inner` kills the linear noise term, `integral_mul_incr_inner_mul` gives `E[W_{ia} W_{jb} | ℱ_r] = 2σ h δδ`, so `½ D²ψ[(0,W),(0,W)]` has conditional mean `σ h ∑_i Δ_{v_i} ψ`.
All terms are bounded (`IsC3b`, `v_bdd`, `b_bdd`) so every product is integrable. Dependencies: D2, D3, D5, D7. ~100 lines.
**D8b (pathwise algebra).**
```lean
/-- D8b: on full steps, `ρ = remT + remQ + riemann1` (pathwise algebra). -/
theorem stepRem_eq_of_full (hS : StoppedSys hk σ ν W ζ Z b C M) (s t : ℝ≥0) (n m : ℕ)
    (p : Samp U N) (hfull : fullStep ζ s t n m p)
    (hvel : ∀ i, (Z (mesh s t n (m + 1)) p i).2 = (Z (mesh s t n m) p i).2 +
      (∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), b u.toNNReal p i) +
        noiseVec hk σ (mesh s t n m) ((t - s) / n) p i)
    (hpos : ∀ i, (Z (mesh s t n (m + 1)) p i).1 = (Z (mesh s t n m) p i).1 +
      ∫ u in (mesh s t n m : ℝ)..(mesh s t n (m + 1) : ℝ), (Z u.toNNReal p i).2) :
    stepRem hk σ ζ Z b (ψ := ψ) s t n m p =
      remT (ψ := ψ) Z s t n m p + remQ hk σ (ψ := ψ) Z s t n m p
        + riemann1 (ψ := ψ) Z b s t n m p := by sorry
```
Proof. Unfold; with `Δ = (∫V, ∫b + W)`, `remT + remQ + riemann1 = ψ(Z+Δ) - ψ(Z) - ½D²ψ[(0,W),(0,W)] - Dψ[(hV, hb + W)]` by linearity of `Dψ` and cancellation of `Dψ[Δ]` and `½D²ψ[Δ,Δ]`. 15 lines.
**D8c (probabilistic remainders).**
```lean
/-- D8c (probabilistic remainders): the Taylor and quadratic remainders on full steps are
`O(h^{1/2})` in `L¹` in total. The constant depends only on `K, C, M, σ, k, N`. -/
theorem sum_remTQ_le (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hψ : IsC3b ψ K) (Tm : ℝ≥0) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (s t : ℝ≥0) (n : ℕ), 0 < n → s ≤ t →
      t ≤ Tm →
      ∫ p, ∑ m ∈ Finset.range n, (if fullStep ζ s t n m p then
          |remT (ψ := ψ) Z s t n m p| + |remQ hk σ (ψ := ψ) Z s t n m p| else 0) ∂(Pr ν W)
        ≤ C₁ * (t - s : ℝ≥0) * Real.sqrt ((t - s : ℝ≥0) / n : ℝ≥0) := by sorry
```
Proof. On a full step all `u ∈ [t_m,t_{m+1}]` satisfy `u < ζ`, so `|V_u| ≤ M` and `|b_u| ≤ C`. Hence, in the sup norm of `Fin k → Phase`, `‖Δ‖ ≤ max(hM, hC + ‖W_m‖)`, and
`‖Δ - (0,W_m)‖ ≤ h(M + C)`. Then `|remT| ≤ (K/6)‖Δ‖³ ≤ c(h³ + ‖W_m‖³)` (`taylor2`) and `|remQ| ≤ (K/2)‖Δ - (0,W)‖(‖Δ‖ + ‖W‖) ≤ c h (h + ‖W_m‖)`,
with `c` depending on `K,M,C`. `W_m` is `√(2σ)` times the increment: `∫‖W_m‖^q = (2σ)^{q/2} h^{q/2} g_q` (`integral_norm_incr_rpow`, with `q = 1, 3` and `k` particles).
Sum over the `n` steps, `n h = t - s`: total `≤ c (t-s) (h² + h^{1/2} + h + h^{1/2})`. Since `h = (t-s)/n ≤ t ≤ Tm`, `h² ≤ Tm^{3/2} h^{1/2}` and `h ≤ Tm^{1/2} h^{1/2}`; take `C₁ = c (1 + Tm)^2`. (The statement quantifies `∀ Tm, ∃ C₁ … t ≤ Tm →`: without the bound on `t` it is false for `n = 1`, `t - s → ∞`.) 80 lines. Dependencies: D3, D5, D8b.
**D8d (first-order Riemann defects, pathwise).**
```lean
theorem sum_riemann1_le (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (s t : ℝ≥0) (n : ℕ) (p : Samp U N) :
    ∑ m ∈ Finset.range n,
        (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0)
      ≤ K * (t - s : ℝ≥0) * (2 * M + 2 * C) := by sorry
```
```lean
/-- D8d (pathwise Riemann defect): `∑_m |riemann1_m| 1_{full} → 0` for every `p`, and is
bounded by `K (t-s) (2M + 2C)`. -/
theorem sum_riemann1_tendsto (hS : StoppedSys hk σ ν W ζ Z b C M) (hψ : IsC3b ψ K)
    (s t : ℝ≥0) (p : Samp U N) :
    Tendsto (fun n : ℕ => ∑ m ∈ Finset.range n,
        (if fullStep ζ s t n m p then |riemann1 (ψ := ψ) Z b s t n m p| else 0))
      atTop (𝓝 0) := by sorry
```
Proof. On a full step `|∫_{I_m}(V_u - V_m)du| ≤ 2Mh`, `|∫_{I_m}(b_u - b_m)du| ≤ 2Ch`, so `|riemann1_m| ≤ K h (2M + 2C)` and the sum is `≤ K (t-s)(2M+2C)`.
For the limit: `∑_m 1_{full_m}|riemann1_m| ≤ K ∑_m ∫_{I_m} (|V_u - V_{⌊u⌋_n}| + |b_u - b_{⌊u⌋_n}|) 1_{⌊u⌋_n < ζ... } du`; the integrand tends to `0` for every `u < ζ` (continuity of `Z` and `ContinuousAt b` there, hypotheses `cont`, `b_cont`) and
is bounded by `2M + 2C`; dominated convergence in `u` (the integrals over `[s,t]` of an indicator that is `0` for `u > ζ` and `⌊u⌋_n < ζ`
eventually fails for `u > ζ`: for `u > ζ`, `⌊u⌋_n ≥ u - h > ζ` once `h < u - ζ`, so the full-step indicator is eventually `0`). 70 lines. Dependencies: D7.
**D8e (the step that contains `ζ`).**
```lean
/-- D8e (straddling step): at most one step straddles `ζ`; its remainder is bounded by a
function of the oscillation of the noise, which tends to `0` and is integrable. -/
theorem sum_strad_tendsto (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hψ : IsC3b ψ K) (s t : ℝ≥0) :
    Tendsto (fun n : ℕ => ∫ p, ∑ m ∈ Finset.range n,
        (if stradStep ζ s t n m p then |stepRem hk σ ζ Z b (ψ := ψ) s t n m p| else 0) ∂(Pr ν W))
      atTop (𝓝 0) := by sorry
```
Proof. Pathwise at most one `m` with `stradStep`; for it `ζ ∈ (t_m, t_{m+1}]`, `Z_{m+1} = Z(ζ)` by `frozen`,
and by `position`, `velocity` (a.e. `p`): `‖Z_{m+1} - Z_m‖ ≤ max(hM, hC + √(2σ) osc_m)` where `osc_m = max_i oscSup(t_m, h)(p.2 i)`; `|stepRem| ≤ K‖Z_{m+1} - Z_m‖ + |stepPoly|` and
`|stepPoly| ≤ K h(M + C) + K √(2σ)‖incr‖ + (K/2)(2σ)‖incr‖²` with `‖incr_m‖ ≤ osc_m` (`incr = w(t_m+h) - w(t_m)`, the endpoint of the interval), so
`|stepRem| ≤ c (h + osc* + osc*²)` where `osc* = max_m osc_m =: Ξ_n(p)`. `Ξ_n(p) ≤ 2 S(p)`, `S = max_i oscSup(s, t-s)(p.2 i)`, integrable by D4 (`q = 2`, union over `i`), `Ξ_n(p) → 0` by uniform continuity of the paths on `[s,t]`
(`CompactSpace.uniformContinuous_of_continuous`/`IsCompact.uniformContinuousOn_of_continuous`). Dominated convergence (`tendsto_integral_of_dominated_convergence`) gives the limit `0`. 80 lines. Dependencies: D4, D7.

### D9. The stopped, killed Dynkin formula (`Formula.lean`, ~150 lines)
```lean
open Classical in
/-- **Mesh Dynkin formula, stopped at `ζ`, with the killing factor `exp(-A)` kept.**
For `G` bounded and `ℱ_s`-measurable,
`E[G (e^{-A_t} ψ(Z_t) - e^{-A_s} ψ(Z_s))]
   = E[G ∫_s^t 1_{u<ζ} e^{-A_u} ((𝓛_{b_u}ψ)(Z_u) - c_u ψ(Z_u)) du]`. -/
theorem dynkin_killed (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K) {s t : ℝ≥0} (hst : s ≤ t)
    {G : Samp U N → ℝ} (hG : Measurable[filt s] G) {B : ℝ} (hB : ∀ p, |G p| ≤ B) :
    ∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Pr ν W)
        - ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Pr ν W)
      = ∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ),
          (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0)) ∂(Pr ν W) := by sorry
```
Proof (fix `s ≤ t`, `n ≥ 1`, `Ψ_m = e^{-A(t_m)} ψ(Z_{t_m})`, `G_m = G e^{-A(t_m)}`: bounded by `B`, `filt s ≤ filt t_m`-measurable by `filt_mono` and `A_adapted`).
1. Telescoping: LHS `= ∑_m E[G(Ψ_{m+1} - Ψ_m)]`, and `Ψ_{m+1} - Ψ_m = e^{-A_m}(ψ_{m+1} - ψ_m) + (e^{-A_{m+1}} - e^{-A_m}) ψ_{m+1}`.
2. First part: `ψ_{m+1} - ψ_m = 1_{A_m} stepPoly + stepRem`. By D8a `∑_m E[G_m 1_{A_m} stepPoly_m] = h ∑_m E[G_m 1_{A_m} genK(Z_{t_m}, b_{t_m})]`. By D8b-e, `|∑_m E[G_m stepRem_m]| ≤ B (C₁ (t-s) √h + E ∑|riemann1| + E ∑_{strad} |stepRem|) → 0`.
3. Second part: `e^{-x}` satisfies `|e^{-x} - 1 + x| ≤ x²/2` for `x ≥ 0`, with `ΔA_m = ∫_{I_m} 1_{u<ζ} c ≤ Cc h`; so `e^{-A_{m+1}} - e^{-A_m} = -e^{-A_m} ΔA_m + O(Cc² h²)` pathwise and `∑_m E[G ψ_{m+1} (…)] = -E[G ∫_s^t 1_{u<ζ} c_u e^{-A_{⌊u⌋}} ψ(Z_{⌈u⌉}) du] + O(h)`.
4. Limit: for each `p` the integrands `1_{⌊u⌋_n<ζ} e^{-A_{⌊u⌋}} genK(Z_{⌊u⌋}, b_{⌊u⌋})` and `c_u 1 e^{-A_{⌊u⌋}} ψ(Z_{⌈u⌉})` converge for all `u ≠ ζ(p)` to the `u`-values (continuity of `Z`, `A`; `ContinuousAt b` and continuity of `(z,β) ↦ genK σ ψ z β` for `ψ ∈ C²`;
`c_u` is the same function on both sides) and are bounded by `k(MK + CK + 3σK)` and `Cc K`; dominated convergence in `u` then in `p` (`tendsto_integral_of_dominated_convergence`, `intervalIntegral.integral_comp_...`; Fubini `integral_integral_swap`
is needed to write `h ∑_m E[...] = E ∫ ...`). The LHS does not depend on `n`; `tendsto_nhds_unique`.
Mathlib: `MeasureTheory.tendsto_integral_of_dominated_convergence`, `intervalIntegral.integral_add_adjacent_intervals`, `Real.add_one_le_exp`, `MeasureTheory.integral_integral_swap`. Dependencies: D2-D8. ~150 lines (assembly).

### D10. Surviving mass, the marginal inequality, the clock (`Formula.lean`/`Clock.lean`)
```lean
open Classical in
/-- **Surviving mass inequality** (`ψ ≥ 0`): the killed expectation on `{t < ζ}` increases at most by
the integral of the generator on `{u < ζ}`. -/
theorem dynkin_surviving (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K) (hψ0 : ∀ z, 0 ≤ ψ z) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ p, (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) * ψ (Z t p) else 0) ∂(Pr ν W)
      ≤ ∫ p, (if (s : ℝ≥0∞) < ζ p then Real.exp (-A s p) * ψ (Z s p) else 0) ∂(Pr ν W)
        + ∫ p, (∫ u in (s : ℝ)..(t : ℝ),
          (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (genK σ ψ (Z u.toNNReal p) (b u.toNNReal p)
              - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0)) ∂(Pr ν W) := by sorry
```
Proof (30 lines). `1_{t<ζ} Ψ_t ≤ 1_{s<ζ} Ψ_t` as `Ψ_t ≥ 0` (`ψ ≥ 0`, `exp > 0`) and `{t < ζ} ⊆ {s < ζ}`. Apply `dynkin_killed` with `G = 1_{s<ζ}` (`filt s`-measurable by D7 `stop`, bounded by `1`), and note `1_{s<ζ} 1_{u<ζ} = 1_{u<ζ}` for `u ≥ s`.
```lean
/-- The unnormalised law at time `t` of the first `k` particles, killed at rate `c` and stopped
at `ζ` (the measure with density `g_k(t)` of the paper, once the clock is averaged out). -/
noncomputable def survMeasure (ν : Measure U) (W : Measure C(ℝ≥0, Pos)) (ζ : Samp U N → ℝ≥0∞)
    (Z : ℝ≥0 → Samp U N → Fin k → Phase) (A : ℝ≥0 → Samp U N → ℝ) (t : ℝ≥0) :
    Measure (Fin k → Phase) :=
  ((Pr ν W).withDensity fun p =>
      ENNReal.ofReal (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) else 0)).map (Z t)

```
```lean
open Classical in
theorem integral_survMeasure (t : ℝ≥0) (hZ : Measurable (Z t)) (hζ : Measurable ζ)
    (hA : Measurable (A t)) {f : (Fin k → Phase) → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ z, |f z| ≤ B) :
    ∫ z, f z ∂(survMeasure ν W ζ Z A t)
      = ∫ p, (if (t : ℝ≥0∞) < ζ p then Real.exp (-A t p) * f (Z t p) else 0) ∂(Pr ν W) := by
  sorry
```
Proof (30 lines): `integral_map` (`Z t` measurable) and `integral_withDensity_eq_integral_toReal_smul` (density `ofReal` of a nonnegative measurable function).
**The inequality that `eq:marginal`/`eq:test` use**, in terms of the measures `μ_u = survMeasure` (densities `g_k(u)` of the paper, see HIERARCHY H1):
```lean
open Classical in
/-- **The inequality used for `eq:marginal`/`eq:test`.** Write `b = b⁰(Z) + ext`, `c ≥ c'(Z)`
(for `W_N ≥ W_k`). For `ψ ≥ 0` and `s ≤ t`:
`∫ψ dμ_t ≤ ∫ψ dμ_s + ∫_s^t [ ∫ (𝓛⁰ψ - c'ψ) dμ_u + E[1_{u<ζ} e^{-A_u} ∑_i ext_i·∇_{v_i}ψ(Z_u)] ] du`.
Here the drift enters only through its `ext` part, left as an expectation (it is converted to the
flux `J_{i,k}` in HIERARCHY by exchangeability). -/
theorem dynkin_marginal (hW : IsWienerMeasure W) (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hc : KillRate ζ c Cc A) (hψ : IsC3b ψ K) (hψ0 : ∀ z, 0 ≤ ψ z) {s t : ℝ≥0} (hst : s ≤ t)
    (b0 : (Fin k → Phase) → Fin k → Pos) (hb0 : Measurable b0)
    (hb0b : ∀ (u : ℝ≥0) p, (u : ℝ≥0∞) < ζ p → ∀ i, ‖b0 (Z u p) i‖ ≤ C)
    (c' : (Fin k → Phase) → ℝ) (hc'm : Measurable c') (hc'0 : ∀ z, 0 ≤ c' z)
    (hc' : ∀ (u : ℝ≥0) p, (u : ℝ≥0∞) < ζ p → c' (Z u p) ≤ c u p) :
    ∫ z, ψ z ∂(survMeasure ν W ζ Z A t) ≤ ∫ z, ψ z ∂(survMeasure ν W ζ Z A s)
      + ∫ u in (s : ℝ)..(t : ℝ),
        ((∫ z, (genK σ ψ z (b0 z) - c' z * ψ z) ∂(survMeasure ν W ζ Z A u.toNNReal))
          + ∫ p, (if live (ζ p) u then Real.exp (-A u.toNNReal p) *
              ∑ i : Fin k, inner ℝ (b u.toNNReal p i - b0 (Z u.toNNReal p) i)
                (gradient (fun v => ψ (Function.update (Z u.toNNReal p) i
                  ((Z u.toNNReal p i).1, v))) (Z u.toNNReal p i).2) else 0) ∂(Pr ν W)) := by
  sorry
```
Proof (40 lines): `dynkin_surviving` with `c` replaced by `c'(Z)` since `ψ ≥ 0`, `e^{-A} ≥ 0`, `c' ≤ c` gives `-c ψ ≤ -c' ψ`; Fubini (`integral_integral_swap`, bounded integrands) to put `∫ du` outside; `genK_split` to separate `b0(z)` (function of the state; becomes
`∫ ... dμ_u`) from the remainder (kept as the expectation `E[1_{u<ζ} e^{-A_u} ∑ ext_i·∇_{v_i}ψ]`, converted into the flux term `J_{i,k}` in H3 of HIERARCHY by exchangeability); `integral_survMeasure`.
In HIERARCHY: `b0 z = (1/N) ∑_{j ≤ k, j ≠ i} K(x_i - x_j)` (the `k`-particle self-force, giving the transport operator `𝒯_k` of the paper), `c' = W_k`, and `ext_i = (1/N) ∑_{j > k} K(X_i - X_j)`.
**Clock.**
```lean
open Classical in
/-- **Clock lemma.** Let `e ~ Exp(1)` be a mark independent of everything else. If `Ψ` and the
integrated rate `a` do not depend on `e`, then `E[Ψ 1_{a_t < e}] = E[Ψ e^{-a_t}]`. -/
theorem clock_survival {U' : Type*} [MeasurableSpace U'] {ν' : Measure U'}
    [IsProbabilityMeasure ν'] (hW : IsWienerMeasure W) (a : Samp U' N → ℝ)
    (ha : Measurable a) (ha0 : ∀ p, 0 ≤ a p) (Ψ : Samp U' N → ℝ) (hΨ : Measurable Ψ) {B : ℝ}
    (hB : ∀ p, |Ψ p| ≤ B) :
    ∫ q : Samp (U' × ℝ) N, Ψ (q.1.1, q.2) * (if a (q.1.1, q.2) < q.1.2 then 1 else 0)
        ∂(Pr (N := N) (ν'.prod (expMeasure 1)) W)
      = ∫ p : Samp U' N, Ψ p * Real.exp (-a p) ∂(Pr ν' W) := by sorry
```
Proof (60 lines). Regroup `Samp (U' × ℝ) N ≅ ((U' × (paths)) × ℝ)` by `measurePreserving_prodAssoc`/`prod_comm`, `integral_prod` (Fubini, bounded `Ψ`) to integrate the clock first; for fixed `p` the inner integral is `Ψ(p)·(expMeasure 1) {e | a p < e} = Ψ(p) e^{-a p}` from `cdf_expMeasure_eq` (confirmed, `1 - cdf`); note `1_{a<e} = 1 - 1_{e ≤ a}` and `a ≥ 0`.
Application: with `e` the clock mark, the stopping time `ζ_c = inf{t : A_t ≥ e}` is a stopping time (D6 with `Zc t p = (A t p, e(p))`, `S = {(x,y) | y ≤ x}` closed) and `{t < ζ_0 ∧ ζ_c} = {t < ζ_0} ∩ {A_t < e}`; so every expectation over the surviving
set including the clock equals the killed expectation with `Ψ = 1_{t<ζ_0} f(Z_t)` (which does not depend on `e`). Hence `g_k` defined with all stops including the clock is `survMeasure` with the factor `e^{-A}` (paper L357-364 and L507-512).

### D11. Interface with the particle ODE (`Glue.lean`, 150-250 lines; the ODE facts are for `Infra/ODE`)
The singular system has no solution beyond its lifetime, and `StoppedSys.frozen` asks for a process defined for all times. The glue is:
```lean
/-- A regularised kernel: smooth, bounded, globally Lipschitz, periodic, equal to `K` at distance
`≥ ρ` from the singular set. -/
structure RegKernel (I : Interaction) (ρ : ℝ) (Kt : Pos → Pos) : Prop where
  lip : ∃ L : ℝ≥0, LipschitzWith L Kt
  bdd : ∃ B : ℝ, ∀ x, ‖Kt x‖ ≤ B
  eq_off : ∀ x, (∀ y ∈ I.geom.periods, ρ ≤ ‖x - y‖) → Kt x = I.K x
  periodic : ∀ y ∈ I.geom.periods, ∀ x, Kt (x + y) = Kt x
```
```lean
theorem exists_regKernel (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ Kt : Pos → Pos, RegKernel I ρ Kt := by sorry
```
```lean
/-- The force with the regularised kernel. -/
noncomputable def forceReg (Kt : Pos → Pos) (N : ℕ) (z : Config N) (i : Fin N) : Pos :=
  ((N : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, Kt ((z i).1 - (z j).1)

```
```lean
/-- The globally defined solution of the regularised system, as a process on `Samp U N`. -/
structure IsRegProcess (Kt : Pos → Pos) (z0 : U → Config N) (σ : ℝ) (ν : Measure U)
    (W : Measure C(ℝ≥0, Pos)) (Zr : ℝ≥0 → Samp U N → Config N) : Prop where
  cont : ∀ p, Continuous fun t => Zr t p
  adapted : ∀ t, Measurable[filt t] (Zr t)
  start : ∀ p, Zr 0 p = z0 p.1
  position : ∀ᵐ p ∂(Pr ν W), ∀ (t : ℝ≥0) (i : Fin N), (Zr t p i).1 = (Zr 0 p i).1 +
    ∫ u in (0 : ℝ)..(t : ℝ), (Zr u.toNNReal p i).2
  velocity : ∀ᵐ p ∂(Pr ν W), ∀ (t : ℝ≥0) (i : Fin N), (Zr t p i).2 = (Zr 0 p i).2 +
    (∫ u in (0 : ℝ)..(t : ℝ), forceReg Kt N (Zr u.toNNReal p) i) +
    Real.sqrt (2 * σ) • (p.2 i t - p.2 i 0)
```
```lean
/-- O1: existence of the regularised process (Lipschitz ODE, global in time; measurability and
adaptedness from continuous dependence on `(z0, w)` and causality). -/
theorem exists_regProcess (I : Interaction) {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt)
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) (z0 : U → Config N) (hz0 : Measurable z0) :
    ∃ Zr, IsRegProcess Kt z0 I.σ ν W Zr := by sorry
```
```lean
/-- `z` is `ρ`-separated: all pairwise distances (modulo the lattice) exceed `ρ`. -/
def IsSep (I : Interaction) (ρ : ℝ) {N : ℕ} (z : Config N) : Prop :=
  ∀ i j : Fin N, i ≠ j → ∀ y ∈ I.geom.periods, ρ < ‖(z i).1 - (z j).1 - y‖

```
```lean
/-- O3: while the regularised process is `ρ`-separated it is the singular solution, and the
lifetime is longer. -/
theorem regProcess_eq_solOf (I : Interaction) {ρ : ℝ} {Kt : Pos → Pos} (hK : RegKernel I ρ Kt)
    {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) {z0 : U → Config N} {Zr : ℝ≥0 → Samp U N → Config N}
    (hZ : IsRegProcess Kt z0 I.σ ν W Zr) :
    ∀ᵐ p ∂(Pr ν W), ∀ T : ℝ≥0, (∀ t ≤ T, IsSep I ρ (Zr t p)) →
      ((T : ℝ≥0∞) < lifetime I p.2 (z0 p.1) ∧
        ∀ (h : (T : ℝ≥0∞) < lifetime I p.2 (z0 p.1)) (t : ℝ≥0), t ≤ T →
          solOf I h t = Zr t p) := by sorry
```
```lean
open Classical in
/-- **Glue.** The first `k` particles of a regularised process, frozen at a stopping time `ζ`
that is at most the first time the process is no longer `ρ`-separated, form a `StoppedSys` with
`b = forceReg` (which equals the true force before `ζ`), bounded by `C` (a function of `ρ`, `N`,
`I`), velocities bounded by `M`. -/
theorem stoppedSys_of_regProcess (I : Interaction) {ρ : ℝ} {Kt : Pos → Pos}
    (hK : RegKernel I ρ Kt) {ν : Measure U} [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)}
    (hW : IsWienerMeasure W) {z0 : U → Config N} {Zr : ℝ≥0 → Samp U N → Config N}
    (hZ : IsRegProcess Kt z0 I.σ ν W Zr) (hk : k ≤ N) (ζ : Samp U N → ℝ≥0∞)
    (hstop : IsStopTime ζ)
    (hsep : ∀ p (t : ℝ≥0), (t : ℝ≥0∞) < ζ p → IsSep I ρ (Zr t p))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ p (t : ℝ≥0), (t : ℝ≥0∞) < ζ p → ∀ i, ‖(Zr t p i).2‖ ≤ M) :
    ∃ C : ℝ, StoppedSys hk I.σ ν W ζ
      (fun t p i => Zr (stopT (ζ p) t) p (Fin.castLE hk i))
      (fun t p i => if (t : ℝ≥0∞) < ζ p then forceReg Kt N (Zr t p) (Fin.castLE hk i) else 0)
      C M := by sorry
```
Proofs.
`exists_regKernel` (60 lines): `K̃ = K (1 - ∑_{y ∈ periods} χ_ρ(· - y))` with `χ_ρ` a smooth bump equal to `1` on `B(0, ρ/2)` and `0` off `B(0,ρ)` (Mathlib `ContDiffBump`, `exists_contDiff_...`); `K` is smooth off the periods
(`Interaction.g_smooth`, `kernel_contDiffOn` already proved in `Infra/ODE/Field.lean`), bounded and Lipschitz on `{dist(x,periods) ≥ ρ/2}` by periodicity (torus: compact; whole space: `K = -∇g` decays, `g_whole`).
`exists_regProcess` (O1, `Infra/ODE`, writer C1; 200 lines): the Lipschitz ODE with continuous forcing `x ↦ forceReg Kt N` is solved pathwise for each `(z0, w)` by Picard iteration (`IsPicardLindelof`, uniform time step since the field is globally Lipschitz), the solution map is continuous in `(z0, w)` (Gronwall,
`norm_le_gronwallBound_of_norm_deriv_right_le`), hence Borel measurable; causality (`Zr t (z0, w) = Zr t (z0, stopPath t w)`: both solve the equation on `[0,t]`, uniqueness) gives `filt t`-measurability (`Measurable.comp` through `past t` and `Measurable.of_comap_le`; because `Zr t` factors measurably through `past t`).
`regProcess_eq_solOf` (O3, ~80 lines): while `Zr` is `ρ`-separated on `[0,T]` it is collision-free and `forceReg = force` there (`RegKernel.eq_off`), so `Zr|_{[0,T]}` is an `IsParticleSol` (a.e. `p`, using `w i 0 = 0` a.e.); separation is an open condition so it persists to `[0, T+ε]` (continuity + compactness),
giving `T < lifetime`; `solOf` is a solution on `[0,T]` and equals `Zr` by uniqueness (`isParticleSol_unique` of `Infra/ODE`, writer C1).
`stoppedSys_of_regProcess` (~100 lines): `stop`, `b_adapted`, `b_meas` from `hstop` and `hZ.adapted` (the indicator `1_{t<ζ}` is `filt t`-measurable), `cont` from `stopT` continuity in `t`, `frozen` from `stopT (ζ) t = ζ` for `ζ ≤ t`, `b_cont` since `{u < ζ}` is open in `u`,
`b_bdd`: before `ζ` the configuration is `ρ`-separated so `‖forceReg‖ ≤ B` (the bound of `RegKernel.bdd`; the better `C_K/ρ²` is not needed), `v_bdd` is `hM`; the equations are `hZ.position/velocity` evaluated at `stopT ζ t`, with
`∫_0^{t ∧ ζ} f = ∫_0^t 1_{u<ζ} f` and `1_{u<ζ} u`-measurability.
Use in HIERARCHY: `Zr` is the regularised process with initial datum `z0(u)` the FRAME-CHANGED configuration (the frame change commutes with the dynamics: `forceReg` is invariant under translations, `V' = V + B₀`, `X' = X + t B₀ + const` solve the same
integral equations with the same noise; so `Z'` is again a regularised process with datum `θ(u)`); `ρ = r_*/2`; `ζ = hitting time of the closed bad set` (D6), which contains `{r_ij ≤ r_*}`, so `ζ` is
at most the first time `Zr` fails `ρ`-separation; and the stops of the paper make `|V| ≤ M√L + 1 =: M` before `ζ`.

## 2. Dependency graph and sizes

`D0 → D1 → D2 → D3 → D8a`; `D4 → D8e`; `D5 → D8a, D8c`; `D6` stands alone (used by D10, D11, HIERARCHY H1); `D7 → D8 → D9 → D10`; `D11` needs the ODE package.
Sizes (lines): D0 100, D1 80, D2 150, D3 120, D4 300, D5 100, D6 120, D7 160, D8a 100, D8b 15, D8c 80, D8d 70, D8e 80, D9 150, D10 100+60, D11 200 (+250 in ODE) = about 2200 plus the ODE items.

**Independent groups (for different writers).** (A) D0-D3: filtration, independence of increments, Gaussian increment moments (pure probability on `C(ℝ≥0,Pos)`; starts first). (B) D4: Brownian oscillation moment (`maximal_ineq`; independent of everything).
(C) D5: Taylor/generator algebra for `C³_b` functions (pure calculus, independent). (D) D6: hitting times are stopping times (needs only D0). (E) D7-D9: mesh, step polynomial and the Dynkin identities (needs A, B, C; D enters only via `dynkin_marginal`'s stopped statements).
(F) D10: clock lemma (needs D7 only for the definition of `live`, and `expMeasure`; otherwise independent). (G) D11: regularised process glue (needs the ODE package of writer C1 and D7).
Groups A, B, C, D are mutually independent, F is nearly so; E and G are the sequential ones.

## 3. What differs from the paper

* The paper applies Itô's formula to `Φ(Z_{ζ∧T})` and to the marginal test functions. Here the same is obtained for `ψ ∈ C³_b` (bounded derivatives) by the mesh argument; the pair test function `Φ` of Lemma angular (smooth after the modification inside
  `r < r_*/2`, compactly supported in `r`, Gaussian decay in `ℓ`) has bounded derivatives of order 1-3 (the paper's own bounds), hence is admissible; its time dependence is none.
* The paper integrates the signed external drift against `∇_uΦ` "at each deterministic time"; in `dynkin_marginal` this is the `ext` term, left as an expectation; the conversion to `J_{1,2}` is exchangeability (HIERARCHY H3).
* `dynkin_killed` requires `|V| ≤ M` and `|b| ≤ C` before `ζ`; the paper has both (stops `|V_i| ≥ M√L` and `r_ij ≤ r_*`).
* No gap found in the paper's use of Itô's formula. One point the paper does not state and that needs care: the process is only a solution up to `ζ < ξ_N`, so `E[ψ(Z_{t∧ζ})]` at the exit time is
  taken for the frozen process `Z_{t∧ζ}` (D7); this is how "the terminal value is taken at the exit itself" (L727) is realised.

## 4. CORRECTED: degenerate cases fixed after review

1. `isStopTime_hitting`: `hmeas` now uses `Metric.infEDist` (value `⊤` on `∅`), proof reads in `ℝ≥0∞`.
2. `mesh_last` and `tendsto_riemann_mesh`: hypothesis `s ≤ t` added.
3. `sum_remTQ_le`: `(Tm : ℝ≥0)` first, then `∃ C₁, ∀ s t n, 0 < n → s ≤ t → t ≤ Tm → …`.
4. `dynkin_marginal`: `b0` measurable with `‖b0 (Z u p) i‖ ≤ C` for `u < ζ p`; `c'` measurable, `0 ≤ c'`; `hc'` only for `u < ζ p`. (Needed for the Bochner integrals to be genuine.)
5. `StoppedSys`: fields `C_nonneg : 0 ≤ C`, `M_nonneg : 0 ≤ M` (for `k = 0` the bounds are void; `sum_riemann1_le` needs `C, M ≥ 0`).
6. `stoppedSys_of_regProcess`: extra hypothesis `hM0 : 0 ≤ M`.
Other statements were re-checked for empty sets, `k = 0`, `N = 0`, `s > t`, large steps, non-measurable integrands: `law_incr`, `integral_*` (bounded measurable `G`, `H` given), `wiener_osc_*` (`h = 0`: both sides `0`; `0^q` with `q ≥ 1`),
`integral_norm_incr_rpow` (`q = 0, h = 0` both sides `1`), `stepRem_eq_of_full`, `sum_riemann1_*` and `sum_strad_tendsto` (`s > t`: `t - s = 0`, all mesh points equal `s`, all increments `0`), `dynkin_killed` (has `s ≤ t`),
`clock_survival` (`Ψ` bounded measurable, `a ≥ 0` measurable), `regProcess_eq_solOf` (`N = 0`: `lifetime = ⊤`, `IsSep` vacuous). The measurability hypotheses of `integral_survMeasure` are explicit.
