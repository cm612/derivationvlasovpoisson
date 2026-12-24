module

public import RieszChaos.Information.Fixed
public import RieszChaos.ProofsB.RieszFlowAux
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.MeanValue
public import CoulombCutoff.Infra.Flow.Existence
public import CoulombCutoff.Infra.Flow.Group
public import CoulombCutoff.Infra.Flow.Liouville

/-!
# Other powers of the force (`prop:variant`, B18)

Statement layer for Proposition 18 (`prop:variant`, TeX 2898–2911) and its
proof outline TeX 2913–2954 of
`riesz-no-cutoff/Coulomb-subcritical-rev1.tex`.

The setup at TeX 2890–2897 replaces the Riesz kernel in both the Vlasov
equation and the `N`-particle Newton system by

```
K_N(x) := x * |x|^(-1 - α_N) * χ_*(|x| / ρ_N),
```

where `χ_*` is smooth, takes values in `[0,1]`, vanishes on `[0,1]` and
equals one on `[2,∞)`.  The paper allows `ρ_N = 0` for the uncut original
force.  This file defines:

* `VariantTailCutoff χ`: the class of admissible cutoffs `χ_*` on
  `[0,∞)` (the paper's `0 ≤ χ_* ≤ 1`, smooth, zero on `[0,1]`, one on
  `[2,∞)`), with the explicit non-vacuous witness
  `fun r => 1 - standardCutoff r`.
* `variantKernel α ρ χ`: the total kernel `K_N` with the convention that
  `ρ = 0` gives the original `rieszKernel α` exactly.  This avoids the
  Lean junk value `1 / 0 = 0`, which would incorrectly make
  `χ_*(|x| / 0) = χ_* 0 = 0` vanish identically.  For `ρ > 0` it equals
  `χ_*(|x| / ρ) • rieszKernel α x`, and at `x = 0` it is `0`.
* `variantRieszField`, `variantRieszAcceleration`,
  `variantRieszParticleField`, `IsVariantRieszParticleFlow`,
  `IsVariantClassicalVlasovOn`: the Vlasov field and Newton system driven
  by `K_N`, with the same off-collision-flow conventions as
  `Setting/ParticleFlow`.
* `VariantDatumRaw`, `IsVariantDatumCore`, `IsFiniteVariantDatum`,
  `IsSmoothVariantDatum`: the `theo:fixed` datum package with an
  `N`-indexed Vlasov profile and `N`-particle flow driven by `K_N`.  The
  initial density `variantDatumInitial x` is a single function independent
  of `N`; the profile `variantDatumProfile x N`, its field and the flow
  `variantDatumFlows x N` can depend on `N` through the kernel parameters
  `α N, ρ N`.  All datum conditions are required for `N ≥ 2`; the
  degenerate `N = 0, 1` configurations are outside the interacting
  particle system and are handled by total definitions only.
* `variantMinExponent logm α ρ`: the minimum
  `min(log m, log(1/ρ_N), 1/(2 - α_N))` of the proof TeX 2968–2972,
  with infinite terms omitted (when `ρ = 0` or `α = 2`): a total real
  definition in which the omitted term is replaced by the already present
  finite term `log m`, which leaves `min` unchanged (`variantMinExponent_of_zero_two`,
  `variantMinExponent_lower_bound`).
* `variantDatumTV`, `variantDatumEventSupProbability`, `variantDatumAffinity`:
  the paper's `‖F_T - Q_T‖_TV`, `sup_{T/2≤t≤T} F_t{Λ_t ≤ x}` and affinity
  built from the `K_N`-driven profile and flow (via the generic definitions
  of `Information.Fixed`; `Q_t` is one of the two choices of TeX 2485–2489).

## Headline declarations (three, matching the three sentences of `prop:variant`)

* `theorem_variant_tv` — part (i), TeX 2899–2902: under
  `1 < α_N ≤ 2`, `α_N → 2`, `ρ_N → 0` (and `ρ_N ≥ 0`), one fixed smooth
  datum and `T > 0` give `‖F_T - Q_T‖_TV → 1` along a subsequence,
  simultaneously for both reference choices `Q_t`.
* `theorem_variant_finite` — part (ii), TeX 2902–2904: under
  `ρ_N ≤ N^{-b}` and `2 - α_N ≤ B / log N` with `b > 0`, `B > 0`, the
  finite-regularity conclusion `eq:fixed` holds for every `M ≥ 6` and
  `P ≥ 1`, with a fixed `C^M` initial datum and constants independent
  of `N`.
* `theorem_variant_supercritical` — part (iii), TeX 2904–2911: for fixed
  `2 < α < 3` and `ρ_N = 0`, a fixed smooth datum and `c,C,T > 0` satisfy
  `sup_{T/2≤t≤T} F_t{Λ_t ≤ exp(c L_N)} ≤ C exp(-exp(c L_N))` for all
  sufficiently large `N`, for both choices of `Q_t`.

The three headline declarations are analytic statements whose proofs remain
OPEN and are recorded with explicit `sorry`.  Every definition in this
file is total, and every other declaration is proved without `sorry`.
-/

set_option linter.style.haveILetI false

@[expose] public section

open Filter MeasureTheory ProbabilityTheory CoulombCutoff
open scoped Topology BigOperators ENNReal

namespace RieszChaos

/-! ## The tail cutoff `χ_*` and the variant kernel `K_N` (TeX 2890–2897) -/

/-- The cutoff class of TeX 2890–2893: `χ_*` is smooth on `[0,∞)`, takes
values in `[0,1]` on `[0,∞)`, vanishes on `[0,1]` and equals one on
`[2,∞)`.  No monotonicity is required (the paper does not state it). -/
structure VariantTailCutoff (χ : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) χ (Set.Ici 0)
  nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ χ r
  le_one : ∀ r : ℝ, 0 ≤ r → χ r ≤ 1
  eq_zero : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → χ r = 0
  eq_one : ∀ r : ℝ, 2 ≤ r → χ r = 1

lemma VariantTailCutoff.mem_Icc {χ : ℝ → ℝ} (hχ : VariantTailCutoff χ)
    {r : ℝ} (hr : 0 ≤ r) : χ r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hχ.nonneg r hr, hχ.le_one r hr⟩

/-- The tail-cutoff class is closed under the change `χ_* = 1 - χ` from
the standing smooth cutoff `SmoothCutoff` of `Setting/Prelude`. -/
lemma variantTailCutoff_of_smoothCutoff {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    VariantTailCutoff (fun r => 1 - χ r) where
  contDiffOn := by
    simpa [Pi.sub_def] using
      (contDiffOn_const.sub hχ.contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) (fun r => (1 : ℝ) - χ r) (Set.Ici 0))
  nonneg := by
    intro r hr
    linarith [(hχ.mem_Icc hr).2]
  le_one := by
    intro r hr
    linarith [(hχ.mem_Icc hr).1]
  eq_zero := by
    intro r hr0 hr1
    rw [hχ.one_of_mem_Icc hr0 hr1]
    norm_num
  eq_one := by
    intro r hr
    rw [hχ.zero_of_mem_Ici hr]
    norm_num

/-- Non-vacuity of the tail-cutoff class. -/
theorem exists_variantTailCutoff : ∃ χ : ℝ → ℝ, VariantTailCutoff χ :=
  ⟨fun r => 1 - standardCutoff r,
    variantTailCutoff_of_smoothCutoff standardCutoff_smooth⟩

/-- The variant kernel `K_N(x) = x |x|^{-1-α} χ_*(|x|/ρ)` of TeX
2890–2893.  The definition is total:

* for `ρ = 0` it is the original kernel `rieszKernel α` (the paper's
  convention "we allow `ρ_N = 0` for the original force", avoiding the
  junk value `|x| / 0 = 0` which would zero the force);
* for `ρ ≠ 0` it is `χ_*(|x| / ρ) • rieszKernel α x`;
* at `x = 0` it is `0`, since `rieszKernel α 0 = 0`.
-/
noncomputable def variantKernel (α ρ : ℝ) (χ : ℝ → ℝ) (x : Pos) : Pos :=
  if ρ = 0 then rieszKernel α x else χ (‖x‖ / ρ) • rieszKernel α x

@[simp] lemma variantKernel_of_zero_cutoff (α : ℝ) (χ : ℝ → ℝ) (x : Pos) :
    variantKernel α 0 χ x = rieszKernel α x := by
  simp [variantKernel]

lemma variantKernel_of_pos {α ρ : ℝ} {χ : ℝ → ℝ} (hρ : 0 < ρ) (x : Pos) :
    variantKernel α ρ χ x = χ (‖x‖ / ρ) • rieszKernel α x := by
  simp [variantKernel, ne_of_gt hρ]

/-- The paper's explicit formula for `x ≠ 0` and `ρ > 0`. -/
lemma variantKernel_eq_tex {α ρ : ℝ} {χ : ℝ → ℝ} (hρ : 0 < ρ) {x : Pos}
    (hx : x ≠ 0) :
    variantKernel α ρ χ x = (χ (‖x‖ / ρ) * ‖x‖ ^ (-(1 + α))) • x := by
  rw [variantKernel_of_pos hρ x, rieszKernel_of_ne_zero α hx, smul_smul]

@[simp] lemma variantKernel_zero_arg (α ρ : ℝ) (χ : ℝ → ℝ) :
    variantKernel α ρ χ 0 = 0 := by
  unfold variantKernel
  split_ifs <;> simp [rieszKernel_zero]

lemma variantKernel_neg (α ρ : ℝ) (χ : ℝ → ℝ) (x : Pos) :
    variantKernel α ρ χ (-x) = -variantKernel α ρ χ x := by
  unfold variantKernel
  by_cases hρ : ρ = 0
  · simp [hρ, rieszKernel_neg]
  · simp [hρ, norm_neg, rieszKernel_neg, smul_neg]

/-- For `ρ > 0`, the cutoff can only decrease the pointwise norm of the
Riesz kernel. -/
lemma norm_variantKernel_le {α ρ : ℝ} {χ : ℝ → ℝ} (hχ : VariantTailCutoff χ)
    (hρ : 0 < ρ) (x : Pos) :
    ‖variantKernel α ρ χ x‖ ≤ ‖rieszKernel α x‖ := by
  rw [variantKernel_of_pos hρ x, norm_smul, Real.norm_eq_abs]
  have hratio : 0 ≤ ‖x‖ / ρ := div_nonneg (norm_nonneg x) hρ.le
  rw [abs_of_nonneg (hχ.nonneg _ hratio)]
  exact mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one _ hratio)

/-- For `ρ > 0` and `|x| ≤ ρ`, the cutoff vanishes on `[0,1]`, so
`K_N(x) = 0`. -/
lemma variantKernel_eq_zero_of_norm_le {α ρ : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (hρ : 0 < ρ) {x : Pos} (hx : ‖x‖ ≤ ρ) :
    variantKernel α ρ χ x = 0 := by
  rw [variantKernel_of_pos hρ x]
  have h0 : 0 ≤ ‖x‖ / ρ := div_nonneg (norm_nonneg x) hρ.le
  have h1 : ‖x‖ / ρ ≤ 1 := (div_le_one hρ).mpr hx
  rw [hχ.eq_zero _ h0 h1, zero_smul]

/-- For `ρ > 0` and `2 ρ ≤ |x|`, the cutoff equals one, so `K_N(x)` is
the original Riesz kernel. -/
lemma variantKernel_eq_rieszKernel_of_two_mul_le {α ρ : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (hρ : 0 < ρ) {x : Pos} (hx : 2 * ρ ≤ ‖x‖) :
    variantKernel α ρ χ x = rieszKernel α x := by
  rw [variantKernel_of_pos hρ x]
  have h2 : 2 ≤ ‖x‖ / ρ := by
    rw [le_div_iff₀ hρ]
    linarith
  rw [hχ.eq_one _ h2, one_smul]

/-- For `ρ > 0`, `variantKernel` agrees with `regularisedKernel` of
`Setting/Prelude` after the change `χ_* = 1 - χ`. -/
lemma variantKernel_eq_regularisedKernel {α ρ : ℝ} {χ : ℝ → ℝ}
    (hρ : 0 < ρ) (x : Pos) :
    variantKernel α ρ (fun r => 1 - χ r) x = regularisedKernel α χ ρ x := by
  rw [variantKernel_of_pos hρ x, regularisedKernel_of_pos hρ x]

/-! ## The Vlasov field and Newton flow driven by `K_N` -/

/-- The Vlasov field `E_t^N = K_N * ρ_t` of TeX 2890–2897, with
`ρ_t = spatialDensity f t`. -/
noncomputable def variantRieszField (α ρ : ℝ) (χ : ℝ → ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, spatialDensity f t y • variantKernel α ρ χ (x - y)

@[simp] lemma variantRieszField_zero_cutoff (α : ℝ) (χ : ℝ → ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) :
    variantRieszField α 0 χ f t x = rieszField α f t x := by
  unfold variantRieszField rieszField
  simp only [variantKernel_of_zero_cutoff]

/-- The `N`-particle acceleration with kernel `K_N` (the analogue of
`rieszAcceleration` in `Setting/ParticleFlow`). -/
noncomputable def variantRieszAcceleration {N : ℕ} (α ρ : ℝ) (χ : ℝ → ℝ)
    (Z : Config N) (i : Fin N) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i,
    variantKernel α ρ χ (configPosition Z i - configPosition Z j)

/-- The `N`-particle vector field `(ẋ, v̇) = (v, 𝔞)` with kernel `K_N`. -/
noncomputable def variantRieszParticleField {N : ℕ} (α ρ : ℝ) (χ : ℝ → ℝ)
    (Z : Config N) : Config N :=
  fun i => (configVelocity Z i, variantRieszAcceleration α ρ χ Z i)

@[simp] lemma variantRieszAcceleration_zero_cutoff {N : ℕ} (α : ℝ) (χ : ℝ → ℝ)
    (Z : Config N) (i : Fin N) :
    variantRieszAcceleration α 0 χ Z i = rieszAcceleration α Z i := by
  unfold variantRieszAcceleration rieszAcceleration
  simp only [variantKernel_of_zero_cutoff]

@[simp] lemma variantRieszParticleField_zero_cutoff {N : ℕ} (α : ℝ) (χ : ℝ → ℝ)
    (Z : Config N) :
    variantRieszParticleField α 0 χ Z = rieszParticleField α Z := by
  funext i
  simp only [variantRieszParticleField, rieszParticleField,
    variantRieszAcceleration_zero_cutoff]

/-- At `N ≤ 1` the acceleration sum is empty. -/
lemma variantRieszAcceleration_eq_zero_of_le_one {N : ℕ} (hN : N ≤ 1)
    (α ρ : ℝ) (χ : ℝ → ℝ) (Z : Config N) (i : Fin N) :
    variantRieszAcceleration α ρ χ Z i = 0 := by
  unfold variantRieszAcceleration
  have hcard : (Finset.univ.erase i).card = 0 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hempty : (Finset.univ.erase i : Finset (Fin N)) = ∅ :=
    Finset.card_eq_zero.mp hcard
  simp [hempty]

/-- A global regular variant flow.  Positive cutoff radii are in this regime:
collisions are allowed, and every configuration has a global trajectory. -/
structure IsRegularVariantFlow {N : ℕ} (α ρ : ℝ) (χ : ℝ → ℝ)
    (S : ℝ → Config N → Config N) : Prop where
  zero : ∀ Z : Config N, S 0 Z = Z
  measurable : ∀ t : ℝ, Measurable (S t)
  deriv : ∀ (t : ℝ) (Z : Config N),
    HasDerivAt (fun s : ℝ => S s Z) (variantRieszParticleField α ρ χ (S t Z)) t
  flow_add : ∀ (s t : ℝ) (Z : Config N), S (s + t) Z = S s (S t Z)
  volume_preserving : ∀ t : ℝ,
    MeasurePreserving (S t) (volume : Measure (Config N)) (volume : Measure (Config N))

/-- The two flow regimes: the singular Riesz flow at `ρ = 0`, and a global
regular flow at positive cutoff radius. -/
def IsVariantRieszParticleFlow {N : ℕ} (α ρ : ℝ) (χ : ℝ → ℝ)
    (S : ℝ → Config N → Config N) : Prop :=
  if ρ = 0 then IsRieszParticleFlow α S else IsRegularVariantFlow α ρ χ S

/-- At `ρ = 0` the `K_N`-flow predicate is the original
`IsRieszParticleFlow α` predicate (for every cutoff `χ`). -/
lemma isVariantRieszParticleFlow_zero_iff {N : ℕ} {α : ℝ} {χ : ℝ → ℝ}
    {S : ℝ → Config N → Config N} :
    IsVariantRieszParticleFlow α 0 χ S ↔ IsRieszParticleFlow α S := by
  constructor
  · intro hS
    simp only [IsVariantRieszParticleFlow] at hS
    exact
      { zero := hS.zero
        measurable := hS.measurable
        deriv := by
          intro t Z hZ
          simpa only [variantRieszParticleField_zero_cutoff] using hS.deriv t Z hZ
        preserves_collisionFree := hS.preserves_collisionFree
        flow_add := hS.flow_add
        volume_preserving := hS.volume_preserving }
  · intro hS
    simp only [IsVariantRieszParticleFlow]
    exact
      { zero := hS.zero
        measurable := hS.measurable
        deriv := by
          intro t Z hZ
          simpa only [variantRieszParticleField_zero_cutoff] using hS.deriv t Z hZ
        preserves_collisionFree := hS.preserves_collisionFree
        flow_add := hS.flow_add
        volume_preserving := hS.volume_preserving }

/-! ## Regularity and global flow of the positive-cutoff kernel -/

private lemma variant_contDiffAt {α ρ : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (hρ : 0 < ρ) {x : Pos} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (variantKernel α ρ χ) x := by
  have hr : 0 < ‖x‖ / ρ := div_pos (norm_pos_iff.mpr hx) hρ
  have hχat : ContDiffAt ℝ 1 χ (‖x‖ / ρ) :=
    (hχ.contDiffOn.of_le (by simp)).contDiffAt (Ici_mem_nhds hr)
  have hnorm : ContDiffAt ℝ 1 (fun y : Pos => ‖y‖) x := contDiffAt_norm ℝ hx
  have hdiv : ContDiffAt ℝ 1 (fun y : Pos => ‖y‖ / ρ) x := hnorm.div_const ρ
  have he : rieszKernel α =ᶠ[𝓝 x] fun y : Pos => (‖y‖ ^ (-(1 + α))) • y := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (norm_pos_iff.mpr hx))] with y hy
    rw [rieszKernel_of_ne_zero α (norm_pos_iff.mp hy)]
  have hpow : ContDiffAt ℝ 1 (fun y : Pos => ‖y‖ ^ (-(1 + α))) x :=
    hnorm.rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  have hK : ContDiffAt ℝ 1 (rieszKernel α) x :=
    (hpow.smul contDiffAt_id).congr_of_eventuallyEq he
  convert (hχat.comp x hdiv).smul hK using 1
  funext y
  rw [variantKernel_of_pos hρ]
  rfl

private lemma variant_differentiable {α ρ : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (hρ : 0 < ρ) :
    Differentiable ℝ (variantKernel α ρ χ) := by
  intro x
  by_cases hx : ‖x‖ < ρ
  · have he : variantKernel α ρ χ =ᶠ[𝓝 x] fun _ => (0 : Pos) := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
      exact variantKernel_eq_zero_of_norm_le hχ hρ hy.le
    exact ((contDiffAt_const (c := (0 : Pos)) (x := x) (n := 1)).congr_of_eventuallyEq he
      |>.differentiableAt one_ne_zero)
  · have hx0 : x ≠ 0 := by
      intro h
      subst x
      simp at hx
      linarith
    exact (variant_contDiffAt hχ hρ hx0).differentiableAt one_ne_zero

private lemma exists_variantKernel_lipschitz {α ρ : ℝ} (hα : 1 < α)
    {χ : ℝ → ℝ} (hχ : VariantTailCutoff χ) (hρ : 0 < ρ) :
    ∃ L : NNReal, LipschitzWith L (variantKernel α ρ χ) := by
  let A : Set Pos := Metric.closedBall 0 (2 * ρ) ∩ {x : Pos | ρ ≤ ‖x‖}
  have hAcompact : IsCompact A :=
    (isCompact_closedBall (0 : Pos) (2 * ρ)).inter_right
      (isClosed_le continuous_const continuous_norm)
  have hcont : ContinuousOn (fderiv ℝ (variantKernel α ρ χ)) A := by
    intro x hx
    have hx0 : x ≠ 0 := by
      have hxle : ρ ≤ ‖x‖ := hx.2
      exact norm_pos_iff.mp (hρ.trans_le hxle)
    exact ((variant_contDiffAt hχ hρ hx0).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  obtain ⟨C, hC⟩ := hAcompact.exists_bound_of_continuousOn hcont
  let D : ℝ := (2 + α) * ρ ^ (-(1 + α))
  let L : ℝ := max 0 (max C D)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL : 0 ≤ L := le_max_left _ _
  have hCL : C ≤ L := (le_max_left C D).trans (le_max_right 0 (max C D))
  have hDL : D ≤ L := (le_max_right C D).trans (le_max_right 0 (max C D))
  have hdiff : Differentiable ℝ (variantKernel α ρ χ) :=
    variant_differentiable hχ hρ
  have hbound : ∀ x : Pos, ‖fderiv ℝ (variantKernel α ρ χ) x‖ ≤ L := by
    intro x
    by_cases hx : ‖x‖ < ρ
    · have he : variantKernel α ρ χ =ᶠ[𝓝 x] fun _ => (0 : Pos) := by
        filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
        exact variantKernel_eq_zero_of_norm_le hχ hρ hy.le
      rw [he.fderiv_eq]
      simpa using hL
    · by_cases hxout : 2 * ρ < ‖x‖
      · have hx0 : x ≠ 0 := by
          intro h
          subst x
          simp at hxout
          linarith
        have he : variantKernel α ρ χ =ᶠ[𝓝 x] rieszKernel α := by
          filter_upwards [continuous_norm.continuousAt.eventually
            (lt_mem_nhds hxout)] with y hy
          exact variantKernel_eq_rieszKernel_of_two_mul_le hχ hρ hy.le
        rw [he.fderiv_eq]
        have hxρ : ρ ≤ ‖x‖ := by linarith
        calc
          ‖fderiv ℝ (rieszKernel α) x‖ ≤ (2 + α) * ‖x‖ ^ (-(1 + α)) :=
            ProofsB.norm_fderiv_rieszKernel_le hα hx0
          _ ≤ D := by
            apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 + α)
            exact Real.rpow_le_rpow_of_nonpos hρ hxρ (by linarith)
          _ ≤ L := hDL
      · have hxA : x ∈ A := by
          refine ⟨?_, le_of_not_gt hx⟩
          simpa [Metric.mem_closedBall, dist_eq_norm] using le_of_not_gt hxout
        exact (hC x hxA).trans hCL
  refine ⟨⟨L, hL⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hdiff z) (fun z _ => hbound z) (Set.mem_univ x) (Set.mem_univ y)

/-- Positive-cutoff flows exist on all configurations and preserve volume. -/
theorem exists_regularVariantFlow {α ρ : ℝ} (hα : 1 < α)
    {χ : ℝ → ℝ} (hχ : VariantTailCutoff χ) (hρ : 0 < ρ) (N : ℕ) :
    ∃ S : ℝ → Config N → Config N, IsRegularVariantFlow α ρ χ S := by
  obtain ⟨L, hL⟩ := exists_variantKernel_lipschitz hα hχ hρ
  have hFL : LipschitzWith (max 1 (2 * L))
      (ProofsB.regField (N := N) (variantKernel α ρ χ)) :=
    ProofsB.regField_lipschitz hL
  obtain ⟨S, hS⟩ := CoulombCutoff.exists_flow_of_lipschitz hFL
  have hfield : ProofsB.regField (N := N) (variantKernel α ρ χ) =
      variantRieszParticleField α ρ χ (N := N) := by
    rfl
  refine ⟨S, {
    zero := hS.zero
    measurable := fun t =>
      ((CoulombCutoff.continuous_flow hFL hS).comp
        (continuous_const.prodMk continuous_id)).measurable
    deriv := fun t Z => by
      rw [← hfield]
      exact hS.deriv Z t
    flow_add := fun s t Z => CoulombCutoff.flow_add hFL hS s t Z
    volume_preserving := fun t =>
      ProofsB.flow_measurePreserving_of_regField hL hS t }⟩

/-- Nonnegative cutoffs have the appropriate flow in both regimes. -/
theorem exists_variantRieszParticleFlow {α ρ : ℝ} (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : VariantTailCutoff χ) (hρ : 0 ≤ ρ) (N : ℕ) :
    ∃ S : ℝ → Config N → Config N, IsVariantRieszParticleFlow α ρ χ S := by
  rcases eq_or_lt_of_le hρ with hzero | hpos
  · subst ρ
    obtain ⟨S, h0, h1, h2, h3, h4, h5⟩ := ProofsB.exists_rieszData α hα N
    have hS : IsRieszParticleFlow α S := ⟨h0, h1, h2, h3, h4, h5⟩
    exact ⟨S, isVariantRieszParticleFlow_zero_iff.mpr hS⟩
  · obtain ⟨S, hS⟩ := exists_regularVariantFlow hα.1 hχ hpos N
    refine ⟨S, ?_⟩
    simpa only [IsVariantRieszParticleFlow, if_neg (ne_of_gt hpos)] using hS


/-- Classical Vlasov solution on `[0,T]` with the field `K_N * ρ_t`. -/
structure IsVariantClassicalVlasovOn (α ρ : ℝ) (χ : ℝ → ℝ) (T : ℝ)
    (f : ℝ → Phase → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => f p.1 p.2)
    ((fixedTimeInterval T) ×ˢ (Set.univ : Set Phase))
  integrable : ∀ t ∈ fixedTimeInterval T, Integrable (f t)
  spatialDensity_integrable : ∀ t ∈ fixedTimeInterval T, ∀ x : Pos,
    Integrable (fun v : Pos => f t (x, v))
  field_integrable : ∀ t ∈ fixedTimeInterval T, ∀ x : Pos,
    Integrable (fun y : Pos =>
      spatialDensity f t y • variantKernel α ρ χ (x - y))
  equation : ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
    fderivWithin ℝ (fun p : ℝ × Phase => f p.1 p.2)
      ((fixedTimeInterval T) ×ˢ (Set.univ : Set Phase)) (t, z)
      (1, (velocity z, variantRieszField α ρ χ f t (position z))) = 0

/-- At `ρ = 0` the `K_N`-Vlasov equation is exactly
`IsFixedClassicalVlasovOn α` (for every cutoff `χ`). -/
lemma isVariantClassicalVlasovOn_zero_iff {α T : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} :
    IsVariantClassicalVlasovOn α 0 χ T f ↔ IsFixedClassicalVlasovOn α T f := by
  constructor
  · intro hf
    exact
      { contDiffOn := hf.contDiffOn
        integrable := hf.integrable
        spatialDensity_integrable := hf.spatialDensity_integrable
        field_integrable := by
          intro t ht x
          simpa only [variantKernel_of_zero_cutoff] using hf.field_integrable t ht x
        equation := by
          intro t ht z
          simpa only [variantRieszField_zero_cutoff] using hf.equation t ht z }
  · intro hf
    exact
      { contDiffOn := hf.contDiffOn
        integrable := hf.integrable
        spatialDensity_integrable := hf.spatialDensity_integrable
        field_integrable := by
          intro t ht x
          simpa only [variantKernel_of_zero_cutoff] using hf.field_integrable t ht x
        equation := by
          intro t ht z
          simpa only [variantRieszField_zero_cutoff] using hf.equation t ht z }

/-! ## The proof's exponent minimum with infinite terms omitted (TeX 2968–2974) -/

/-- The quantity
`min(log m, log(1/ρ), 1/(2-α))` of the proof of `prop:variant`
(TeX 2968–2972), total in all real arguments with the convention that an
infinite term is omitted:

* when `ρ = 0` the term `log(1/ρ)` is replaced by `logm`;
* when `α = 2` the term `1/(2-α)` is replaced by `logm`.

Because `logm` is already the first argument of the outer `min`, replacing
an infinite term by `logm` leaves the minimum unchanged, and this avoids
the Lean junk values `Real.log 0 = 0` and `1 / 0 = 0`. -/
noncomputable def variantMinExponent (logm α ρ : ℝ) : ℝ :=
  min logm
    (min (if ρ = 0 then logm else Real.log (1 / ρ))
         (if α = 2 then logm else 1 / (2 - α)))

lemma variantMinExponent_le_logm (logm α ρ : ℝ) :
    variantMinExponent logm α ρ ≤ logm :=
  min_le_left _ _

lemma variantMinExponent_eq_of_ne_zero_ne_two {logm α ρ : ℝ}
    (hρ : ρ ≠ 0) (hα : α ≠ 2) :
    variantMinExponent logm α ρ =
      min logm (min (Real.log (1 / ρ)) (1 / (2 - α))) := by
  simp [variantMinExponent, hρ, hα]

lemma variantMinExponent_le_log_inv {logm α ρ : ℝ} (hρ : ρ ≠ 0) :
    variantMinExponent logm α ρ ≤ Real.log (1 / ρ) := by
  unfold variantMinExponent
  rw [ite_eq_right hρ]
  exact (min_le_right _ _).trans (min_le_left _ _)

lemma variantMinExponent_le_inv_sub {logm α ρ : ℝ} (hα : α ≠ 2) :
    variantMinExponent logm α ρ ≤ 1 / (2 - α) := by
  unfold variantMinExponent
  rw [ite_eq_right hα]
  exact (min_le_right _ _).trans (min_le_right _ _)

lemma variantMinExponent_of_rho_zero (logm α : ℝ) :
    variantMinExponent logm α 0 =
      min logm (if α = 2 then logm else 1 / (2 - α)) := by
  simp [variantMinExponent]

lemma variantMinExponent_of_alpha_two (logm ρ : ℝ) :
    variantMinExponent logm 2 ρ =
      min logm (if ρ = 0 then logm else Real.log (1 / ρ)) := by
  unfold variantMinExponent
  simp only [↓reduceIte]
  rw [← min_assoc, min_eq_left (min_le_left _ _)]

@[simp] lemma variantMinExponent_of_zero_two (logm : ℝ) :
    variantMinExponent logm 2 0 = logm := by
  simp [variantMinExponent]

/-- Under the quantitative assumptions `0 ≤ ρ ≤ N^{-b}` and
`0 ≤ 2 - α ≤ B / log N` with `b, B > 0`, if `log m ≥ c₀ log N`, then
the omitted-infinite-terms minimum is at least
`min c₀ (min b (1/B)) * log N` for every `N ≥ 2` (including the cases
`ρ = 0` and `α = 2`, where the corresponding term is infinite and
omitted). -/
lemma variantMinExponent_lower_bound {N : ℕ} (hN : 2 ≤ N)
    {b B c₀ α ρ logm : ℝ} (hb : 0 < b) (hB : 0 < B) (hc₀ : 0 < c₀)
    (hα2 : α ≤ 2) (hρ0 : 0 ≤ ρ)
    (hρ_bound : ρ ≤ (N : ℝ) ^ (-b))
    (hα_bound : 2 - α ≤ B / Real.log (N : ℝ))
    (hlogm : c₀ * Real.log (N : ℝ) ≤ logm) :
    min c₀ (min b (1 / B)) * Real.log (N : ℝ) ≤
      variantMinExponent logm α ρ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) hN)
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hN)
  let L : ℝ := Real.log (N : ℝ)
  have hLpos : 0 < L := Real.log_pos hNgt1
  let c : ℝ := min c₀ (min b (1 / B))
  have hcpos : 0 < c :=
    lt_min hc₀ (lt_min hb (one_div_pos.mpr hB))
  have hcle_c0 : c ≤ c₀ := min_le_left _ _
  have hcle_b : c ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hcle_Binv : c ≤ 1 / B := (min_le_right _ _).trans (min_le_right _ _)
  have h1 : c * L ≤ logm := by
    calc c * L ≤ c₀ * L := mul_le_mul_of_nonneg_right hcle_c0 hLpos.le
      _ ≤ logm := hlogm
  have h2 : c * L ≤ (if ρ = 0 then logm else Real.log (1 / ρ)) := by
    by_cases hρ : ρ = 0
    · rw [ite_eq_left hρ]
      exact h1
    · rw [ite_eq_right hρ]
      have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ)
      have hpow_inv : ((N : ℝ) ^ (-b))⁻¹ = (N : ℝ) ^ b := by
        rw [Real.rpow_neg hNpos.le b, inv_inv]
      have hinv : (N : ℝ) ^ b ≤ 1 / ρ := by
        have hle : ((N : ℝ) ^ (-b))⁻¹ ≤ ρ⁻¹ :=
          inv_anti₀ hρpos hρ_bound
        simpa [hpow_inv, one_div] using hle
      have hlog_le : Real.log ((N : ℝ) ^ b) ≤ Real.log (1 / ρ) :=
        Real.log_le_log (Real.rpow_pos_of_pos hNpos b) hinv
      have hlog_eq : Real.log ((N : ℝ) ^ b) = b * L := by
        rw [Real.log_rpow hNpos b]
      calc c * L ≤ b * L := mul_le_mul_of_nonneg_right hcle_b hLpos.le
        _ = Real.log ((N : ℝ) ^ b) := by rw [hlog_eq]
        _ ≤ Real.log (1 / ρ) := hlog_le
  have h3 : c * L ≤ (if α = 2 then logm else 1 / (2 - α)) := by
    by_cases hα : α = 2
    · rw [ite_eq_left hα]
      exact h1
    · rw [ite_eq_right hα]
      have hαlt : α < 2 := lt_of_le_of_ne hα2 hα
      have hgap : 0 < 2 - α := sub_pos.mpr hαlt
      have hgap_bound : 2 - α ≤ B / L := by
        simpa [L] using hα_bound
      have hinv_gap : L / B ≤ 1 / (2 - α) := by
        have hle : (B / L)⁻¹ ≤ (2 - α)⁻¹ := inv_anti₀ hgap hgap_bound
        have hBL : (B / L)⁻¹ = L / B := by
          field_simp [hLpos.ne', hB.ne']
        rw [hBL] at hle
        simpa [one_div] using hle
      calc c * L ≤ (1 / B) * L := mul_le_mul_of_nonneg_right hcle_Binv hLpos.le
        _ = L / B := by ring
        _ ≤ 1 / (2 - α) := hinv_gap
  unfold variantMinExponent
  exact le_min h1 (le_min h2 h3)

/-! ## Variant datum packages (with the initial density independent of `N`) -/

/-- Raw bundled datum for `prop:variant`: the initial density `f₀` (a
single function independent of `N`), the `N`-indexed Vlasov profile
`f^N_t` (driven by `K_N`), and the `N`-particle Newton flows `S_N`
(also driven by `K_N`). -/
abbrev VariantDatumRaw : Type :=
  (Phase → ℝ) ×
    ((N : ℕ) → ℝ → Phase → ℝ) ×
    ((N : ℕ) → ℝ → Config N → Config N)

/-- Initial density of a variant datum; it is shared by all particle
numbers `N`. -/
def variantDatumInitial (x : VariantDatumRaw) : Phase → ℝ := x.1

/-- The Vlasov profile `f^N_t` of a variant datum at particle number `N`. -/
def variantDatumProfile (x : VariantDatumRaw) (N : ℕ) : ℝ → Phase → ℝ :=
  x.2.1 N

/-- The `N`-particle Newton flow family of a variant datum. -/
def variantDatumFlows (x : VariantDatumRaw) :
    (N : ℕ) → ℝ → Config N → Config N :=
  x.2.2

/-- Core properties of a datum for `prop:variant` on a horizon `T > 0`:
positivity, classical Vlasov solution with kernel `K_N`, unit mass,
bounded Lipschitz field and score, and `K_N`-Newton flows, all for
`N ≥ 2`.  The degenerate `N = 0, 1` interaction is treated separately by
the total definitions and the `N₀ ≥ 2` thresholds of the statements. -/
structure IsVariantDatumCore (T : ℝ) (α ρ : ℕ → ℝ) (χ : ℝ → ℝ)
    (x : VariantDatumRaw) : Prop where
  hT : 0 < T
  initial_eq : ∀ N : ℕ, 2 ≤ N →
    variantDatumProfile x N 0 = variantDatumInitial x
  positive : ∀ N : ℕ, 2 ≤ N →
    ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
      0 < variantDatumProfile x N t z
  classical : ∀ N : ℕ, 2 ≤ N →
    IsVariantClassicalVlasovOn (α N) (ρ N) χ T (variantDatumProfile x N)
  mass_one : ∀ N : ℕ, 2 ≤ N → ∀ t ∈ fixedTimeInterval T,
    (∫ z : Phase,
      variantDatumProfile x N t z ∂(volume : Measure Phase)) = 1
  field_boundedLipschitz : ∀ N : ℕ, 2 ≤ N → FixedBoundedLipschitzOn T
    (fun t z => variantRieszField (α N) (ρ N) χ (variantDatumProfile x N)
      t (position z))
  score_boundedLipschitz : ∀ N : ℕ, 2 ≤ N →
    FixedBoundedLipschitzOn T (velocityScore (variantDatumProfile x N))
  flows : ∀ N : ℕ, 2 ≤ N →
    IsVariantRieszParticleFlow (α N) (ρ N) χ (variantDatumFlows x N)

/-- Finite-regularity variant datum of `prop:variant`: initial density and
all `f^N_t` are `C^M` in the phase variable, every phase derivative
through order `M` has rapid decay uniformly in the particle number
`N ≥ 2` and on `[0,T]`, and the core properties hold. -/
structure IsFiniteVariantDatum (M : ℕ) (T : ℝ) (α ρ : ℕ → ℝ)
    (χ : ℝ → ℝ) (x : VariantDatumRaw) : Prop
    extends IsVariantDatumCore T α ρ χ x where
  contDiff_initial : ContDiff ℝ (M : ℕ∞) (variantDatumInitial x)
  contDiff_time : ∀ N : ℕ, 2 ≤ N → ∀ t ∈ fixedTimeInterval T,
    ContDiff ℝ (M : ℕ∞) (variantDatumProfile x N t)
  rapid_decay : ∀ j : ℕ, j ≤ M → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k *
        ‖iteratedFDeriv ℝ j (variantDatumProfile x N t) z‖ ≤ C

/-- Smooth variant datum of `prop:variant`: `C^∞` with rapid decay at all
orders uniformly in `N ≥ 2` and on `[0,T]`. -/
structure IsSmoothVariantDatum (T : ℝ) (α ρ : ℕ → ℝ) (χ : ℝ → ℝ)
    (x : VariantDatumRaw) : Prop
    extends IsVariantDatumCore T α ρ χ x where
  contDiff_initial : ContDiff ℝ (⊤ : ℕ∞) (variantDatumInitial x)
  contDiff_time : ∀ N : ℕ, 2 ≤ N → ∀ t ∈ fixedTimeInterval T,
    ContDiff ℝ (⊤ : ℕ∞) (variantDatumProfile x N t)
  rapid_decay : ∀ j k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, 2 ≤ N → ∀ t ∈ fixedTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k *
        ‖iteratedFDeriv ℝ j (variantDatumProfile x N t) z‖ ≤ C

lemma IsSmoothVariantDatum.toFinite {T : ℝ} {α ρ : ℕ → ℝ} {χ : ℝ → ℝ}
    {x : VariantDatumRaw} (hx : IsSmoothVariantDatum T α ρ χ x) (M : ℕ) :
    IsFiniteVariantDatum M T α ρ χ x where
  toIsVariantDatumCore := hx.toIsVariantDatumCore
  contDiff_initial := hx.contDiff_initial.of_le (by simp)
  contDiff_time N hN t ht := (hx.contDiff_time N hN t ht).of_le (by simp)
  rapid_decay j _ k := by
    obtain ⟨C, hC0, hC⟩ := hx.rapid_decay j k
    exact ⟨C, hC0, fun N hN t ht z => hC N hN t ht z⟩

/-! ## Basic consequences of the variant datum core -/

lemma IsVariantDatumCore.initial_mass_one {T : ℝ} {α ρ : ℕ → ℝ}
    {χ : ℝ → ℝ} {x : VariantDatumRaw}
    (hx : IsVariantDatumCore T α ρ χ x) :
    (∫ z : Phase, variantDatumInitial x z ∂(volume : Measure Phase)) = 1 := by
  have h0 : (0 : ℝ) ∈ fixedTimeInterval T := ⟨le_rfl, le_of_lt hx.hT⟩
  have hm := hx.mass_one 2 (by norm_num) 0 h0
  rw [hx.initial_eq 2 (by norm_num)] at hm
  exact hm

lemma IsVariantDatumCore.initial_nonneg {T : ℝ} {α ρ : ℕ → ℝ}
    {χ : ℝ → ℝ} {x : VariantDatumRaw}
    (hx : IsVariantDatumCore T α ρ χ x) (z : Phase) :
    0 ≤ variantDatumInitial x z := by
  have h0 : (0 : ℝ) ∈ fixedTimeInterval T := ⟨le_rfl, le_of_lt hx.hT⟩
  have hpos := hx.positive 2 (by norm_num) 0 h0 z
  rw [hx.initial_eq 2 (by norm_num)] at hpos
  exact le_of_lt hpos

lemma IsVariantDatumCore.initial_integrable {T : ℝ} {α ρ : ℕ → ℝ}
    {χ : ℝ → ℝ} {x : VariantDatumRaw}
    (hx : IsVariantDatumCore T α ρ χ x) :
    Integrable (variantDatumInitial x) (volume : Measure Phase) := by
  have h0 : (0 : ℝ) ∈ fixedTimeInterval T := ⟨le_rfl, le_of_lt hx.hT⟩
  have hint := (hx.classical 2 (by norm_num)).integrable 0 h0
  rw [hx.initial_eq 2 (by norm_num)] at hint
  exact hint

lemma IsVariantDatumCore.initialProductLaw_isProbability {T : ℝ}
    {α ρ : ℕ → ℝ} {χ : ℝ → ℝ} {x : VariantDatumRaw}
    (hx : IsVariantDatumCore T α ρ χ x) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (variantDatumInitial x) N) := by
  apply isProbabilityMeasure_initialProductLaw
  exact isProbabilityMeasure_oneParticleMeasure hx.initial_integrable
    hx.initial_nonneg hx.initial_mass_one

lemma IsVariantDatumCore.particleLaw_isProbability {T : ℝ}
    {α ρ : ℕ → ℝ} {χ : ℝ → ℝ} {x : VariantDatumRaw}
    (hx : IsVariantDatumCore T α ρ χ x) (N : ℕ) (t : ℝ) :
    IsProbabilityMeasure
      (particleLaw (variantDatumFlows x N) (variantDatumInitial x) t) :=
  isProbabilityMeasure_particleLaw (hx.initialProductLaw_isProbability N)
    (variantDatumFlows x N) t

lemma IsVariantDatumCore.referenceMeasure_isProbability {T : ℝ}
    {α ρ : ℕ → ℝ} {χ : ℝ → ℝ} {x : VariantDatumRaw}
    (hx : IsVariantDatumCore T α ρ χ x) (choice : FixedQChoice)
    {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ fixedTimeInterval T) :
    IsProbabilityMeasure
      (fixedReferenceMeasure choice (variantDatumProfile x N) N t) := by
  apply fixedReferenceMeasure_isProbability choice
  · exact (hx.classical N hN).integrable t ht
  · intro z
    exact le_of_lt (hx.positive N hN t ht z)
  · exact hx.mass_one N hN t ht
  · exact fixedW_integral_one

lemma IsVariantDatumCore.referenceLaw_isProbability {T : ℝ}
    {α ρ : ℕ → ℝ} {χ : ℝ → ℝ} {x : VariantDatumRaw}
    (hx : IsVariantDatumCore T α ρ χ x) (choice : FixedQChoice)
    {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : t ∈ fixedTimeInterval T) :
    IsProbabilityMeasure
      (fixedReferenceLaw choice (variantDatumProfile x N) N t) :=
  fixedReferenceLaw_isProbability choice
    (hx.referenceMeasure_isProbability choice hN ht)

/-! ## The paper's $F_t$, $Q_t$, $\Lambda_t$ and distance for a variant datum -/

/-- The `N`-particle law `F_t` of a variant datum at time `t`, built from
the `K_N`-flow `variantDatumFlows x N` and the initial density
`variantDatumInitial x` (which is independent of `N`). -/
noncomputable def variantDatumParticleLaw (x : VariantDatumRaw) (N : ℕ)
    (t : ℝ) : Measure (Config N) :=
  particleLaw (variantDatumFlows x N) (variantDatumInitial x) t

/-- The reference product law `Q_t` for a variant datum, with profile
`variantDatumProfile x N` (driven by `K_N`) and either choice of
`q_t = f_t` or `(1 - N^{-1}) f_t + N^{-1} W`. -/
noncomputable def variantDatumReferenceLaw (choice : FixedQChoice)
    (x : VariantDatumRaw) (N : ℕ) (t : ℝ) : Measure (Config N) :=
  fixedReferenceLaw choice (variantDatumProfile x N) N t

/-- `Λ_t = log(F_t / Q_t)` of TeX 2488–2489 for a variant datum.  It is
the generic `fixedLogLikelihood` evaluated on the `K_N`-profile and flow;
the profile at zero equals the initial density for `N ≥ 2`. -/
noncomputable def variantDatumLogLikelihood (x : VariantDatumRaw) (N : ℕ)
    (choice : FixedQChoice) (t : ℝ) : Config N → ℝ :=
  fixedLogLikelihood N choice (variantDatumFlows x N) (variantDatumProfile x N) t

/-- Event probability `F_t{Λ_t ≤ x}` of `prop:variant`. -/
noncomputable def variantDatumEventProbability (x : VariantDatumRaw) (N : ℕ)
    (choice : FixedQChoice) (t threshold : ℝ) : ℝ :=
  fixedEventProbability N choice (variantDatumFlows x N)
    (variantDatumProfile x N) t threshold

/-- `sup_{T/2 ≤ t ≤ T} F_t{Λ_t ≤ x}` of `prop:variant`. -/
noncomputable def variantDatumEventSupProbability (x : VariantDatumRaw)
    (T : ℝ) (N : ℕ) (choice : FixedQChoice) (threshold : ℝ) : ℝ :=
  fixedEventSupProbability T N choice (variantDatumFlows x N)
    (variantDatumProfile x N) threshold

/-- The affinity `𝒜(F_t, Q_t)` of TeX 2521–2522 for a variant datum. -/
noncomputable def variantDatumAffinity (x : VariantDatumRaw) (N : ℕ)
    (choice : FixedQChoice) (t : ℝ) : ℝ :=
  fixedAffinity N choice (variantDatumFlows x N) (variantDatumProfile x N) t

/-- The paper's total-variation distance `‖F_T - Q_T‖_TV` for a variant
datum. -/
noncomputable def variantDatumTV (x : VariantDatumRaw) (N : ℕ)
    (choice : FixedQChoice) (T : ℝ) : ℝ :=
  tvDistPaper (variantDatumParticleLaw x N T)
    (variantDatumReferenceLaw choice x N T)

lemma variantDatumTV_nonneg (x : VariantDatumRaw) (N : ℕ)
    (choice : FixedQChoice) (T : ℝ) :
    0 ≤ variantDatumTV x N choice T :=
  tvDistPaper_nonneg _ _

lemma variantDatumTV_le_one {T : ℝ} {α ρ : ℕ → ℝ} {χ : ℝ → ℝ}
    {x : VariantDatumRaw} (hx : IsVariantDatumCore T α ρ χ x)
    {N : ℕ} (hN : 2 ≤ N) (choice : FixedQChoice) :
    variantDatumTV x N choice T ≤ 1 := by
  have hT : 0 ≤ T := le_of_lt hx.hT
  have hTmem : T ∈ fixedTimeInterval T := ⟨hT, le_rfl⟩
  haveI : IsProbabilityMeasure (variantDatumParticleLaw x N T) :=
    hx.particleLaw_isProbability N T
  haveI : IsProbabilityMeasure (variantDatumReferenceLaw choice x N T) :=
    hx.referenceLaw_isProbability choice hN hTmem
  exact tvDistPaper_le_one _ _

lemma variantDatumEventProbability_nonneg (x : VariantDatumRaw) (N : ℕ)
    (choice : FixedQChoice) (t threshold : ℝ) :
    0 ≤ variantDatumEventProbability x N choice t threshold :=
  fixedEventProbability_nonneg N choice _ _ t threshold

lemma variantDatumEventProbability_le_one {T : ℝ} {α ρ : ℕ → ℝ}
    {χ : ℝ → ℝ} {x : VariantDatumRaw}
    (hx : IsVariantDatumCore T α ρ χ x) {N : ℕ} (hN : 2 ≤ N)
    (choice : FixedQChoice) (t threshold : ℝ) :
    variantDatumEventProbability x N choice t threshold ≤ 1 := by
  haveI : IsProbabilityMeasure
      (particleLaw (variantDatumFlows x N) (variantDatumProfile x N 0) t) := by
    rw [hx.initial_eq N hN]
    exact hx.particleLaw_isProbability N t
  exact fixedEventProbability_le_one N choice (variantDatumFlows x N)
    (variantDatumProfile x N) t threshold

lemma variantDatumEventSupProbability_nonneg {T : ℝ} {α ρ : ℕ → ℝ}
    {χ : ℝ → ℝ} {x : VariantDatumRaw}
    (hx : IsVariantDatumCore T α ρ χ x) {N : ℕ} (hN : 2 ≤ N)
    (choice : FixedQChoice) (threshold : ℝ) :
    0 ≤ variantDatumEventSupProbability x T N choice threshold := by
  have hprob : ∀ t ∈ fixedMidTimeInterval T,
      IsProbabilityMeasure
        (particleLaw (variantDatumFlows x N) (variantDatumProfile x N 0) t) := by
    intro t _
    rw [hx.initial_eq N hN]
    exact hx.particleLaw_isProbability N t
  exact fixedEventSupProbability_nonneg (le_of_lt hx.hT) N choice
    (variantDatumFlows x N) (variantDatumProfile x N) threshold hprob

lemma variantDatumEventSupProbability_le_one {T : ℝ} {α ρ : ℕ → ℝ}
    {χ : ℝ → ℝ} {x : VariantDatumRaw}
    (hx : IsVariantDatumCore T α ρ χ x) {N : ℕ} (hN : 2 ≤ N)
    (choice : FixedQChoice) (threshold : ℝ) :
    variantDatumEventSupProbability x T N choice threshold ≤ 1 := by
  have hprob : ∀ t ∈ fixedMidTimeInterval T,
      IsProbabilityMeasure
        (particleLaw (variantDatumFlows x N) (variantDatumProfile x N 0) t) := by
    intro t _
    rw [hx.initial_eq N hN]
    exact hx.particleLaw_isProbability N t
  exact fixedEventSupProbability_le_one (le_of_lt hx.hT) N choice
    (variantDatumFlows x N) (variantDatumProfile x N) threshold hprob

/-! ## Compatibility with the `theo:fixed` datum package at `α = 2, ρ = 0` -/

/-- Regard a `theo:fixed` datum as a variant datum with constant profile
in `N` and constant sequences `α_N = 2`, `ρ_N = 0`. -/
def variantDatumOfFixed (x : FixedDatumRaw) : VariantDatumRaw :=
  (fixedDatumInitial x, fun _ => fixedDatumProfile x, fixedDatumFlows x)

@[simp] lemma variantDatumInitial_ofFixed (x : FixedDatumRaw) :
    variantDatumInitial (variantDatumOfFixed x) = fixedDatumInitial x := rfl

@[simp] lemma variantDatumProfile_ofFixed (x : FixedDatumRaw) (N : ℕ) :
    variantDatumProfile (variantDatumOfFixed x) N = fixedDatumProfile x := rfl

@[simp] lemma variantDatumFlows_ofFixed (x : FixedDatumRaw) :
    variantDatumFlows (variantDatumOfFixed x) = fixedDatumFlows x := rfl

lemma fixedDatumCore_to_variantCore {T : ℝ} {x : FixedDatumRaw}
    (hx : FixedDatumCore T x) (χ : ℝ → ℝ) :
    IsVariantDatumCore T (fun _ : ℕ => (2 : ℝ)) (fun _ : ℕ => (0 : ℝ)) χ
      (variantDatumOfFixed x) where
  hT := hx.hT
  initial_eq N _ := by simpa using hx.initial_eq
  positive N _ t ht z := by simpa using hx.positive t ht z
  classical N _ := by
    simpa [isVariantClassicalVlasovOn_zero_iff] using hx.classical
  mass_one N _ t ht := by simpa using hx.mass_one t ht
  field_boundedLipschitz N _ := by
    simpa [variantRieszField_zero_cutoff] using hx.field_boundedLipschitz
  score_boundedLipschitz N _ := by simpa using hx.score_boundedLipschitz
  flows N _ := by
    simpa [isVariantRieszParticleFlow_zero_iff] using hx.flows N

lemma finiteFixedDatum_to_variant {M : ℕ} {T : ℝ} {x : FixedDatumRaw}
    (hx : IsFiniteFixedDatum M T x) (χ : ℝ → ℝ) :
    IsFiniteVariantDatum M T (fun _ : ℕ => (2 : ℝ)) (fun _ : ℕ => (0 : ℝ)) χ
      (variantDatumOfFixed x) where
  toIsVariantDatumCore := fixedDatumCore_to_variantCore hx.toFixedDatumCore χ
  contDiff_initial := by simpa using hx.contDiff_initial
  contDiff_time N _ t ht := by simpa using hx.contDiff_time t ht
  rapid_decay j hj k := by
    obtain ⟨C, hC0, hC⟩ := hx.rapid_decay j hj k
    exact ⟨C, hC0, fun N _ t ht z => by simpa using hC t ht z⟩

lemma smoothFixedDatum_to_variant {T : ℝ} {x : FixedDatumRaw}
    (hx : IsSmoothFixedDatum T x) (χ : ℝ → ℝ) :
    IsSmoothVariantDatum T (fun _ : ℕ => (2 : ℝ)) (fun _ : ℕ => (0 : ℝ)) χ
      (variantDatumOfFixed x) where
  toIsVariantDatumCore := fixedDatumCore_to_variantCore hx.toFixedDatumCore χ
  contDiff_initial := by simpa using hx.contDiff_initial
  contDiff_time N _ t ht := by simpa using hx.contDiff_time t ht
  rapid_decay j k := by
    obtain ⟨C, hC0, hC⟩ := hx.rapid_decay j k
    exact ⟨C, hC0, fun N _ t ht z => by simpa using hC t ht z⟩

/-! ## Quantitative hypotheses imply the qualitative limits -/

lemma variant_tendsto_const_div_log (B : ℝ) :
    Tendsto (fun N : ℕ => B / Real.log (N : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹) atTop (𝓝 0) :=
    hlog.inv_tendsto_atTop
  have hmul : Tendsto (fun N : ℕ => B * (Real.log (N : ℝ))⁻¹) atTop
      (𝓝 (B * 0)) := hinv.const_mul B
  simpa [div_eq_mul_inv] using hmul

/-- The quantitative bounds `α_N ≤ 2` and
`2 - α_N ≤ B / log N` for `N ≥ 2` imply `α_N → 2`. -/
lemma variant_tendsto_alpha_of_quantitative
    {α : ℕ → ℝ} {B : ℝ}
    (hα_range : ∀ N : ℕ, 2 ≤ N → 1 < α N ∧ α N ≤ 2)
    (hα_bound : ∀ N : ℕ, 2 ≤ N → 2 - α N ≤ B / Real.log (N : ℝ)) :
    Tendsto α atTop (𝓝 2) := by
  have hup : Tendsto (fun N : ℕ => (2 : ℝ) - B / Real.log (N : ℝ)) atTop
      (𝓝 2) := by
    have := (variant_tendsto_const_div_log B).const_sub 2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hup tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hgap := (hα_range N hN).2
    have hbd := hα_bound N hN
    linarith
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact (hα_range N hN).2

/-- The quantitative bounds `0 ≤ ρ_N ≤ N^{-b}` with `b > 0` for `N ≥ 2`
imply `ρ_N → 0`. -/
lemma variant_tendsto_rho_of_quantitative
    {ρ : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hρ_nonneg : ∀ N : ℕ, 2 ≤ N → 0 ≤ ρ N)
    (hρ_bound : ∀ N : ℕ, 2 ≤ N → ρ N ≤ (N : ℝ) ^ (-b)) :
    Tendsto ρ atTop (𝓝 0) := by
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (-b)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact hρ_nonneg N hN
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact hρ_bound N hN

/-! ## Identification of the variant event with its `K_N` particle law -/

lemma variantDatumEventProbability_eq {T : ℝ} {α ρ : ℕ → ℝ}
    {χ : ℝ → ℝ} {x : VariantDatumRaw}
    (hx : IsVariantDatumCore T α ρ χ x) {N : ℕ} (hN : 2 ≤ N)
    (choice : FixedQChoice) (t threshold : ℝ) :
    variantDatumEventProbability x N choice t threshold =
      (variantDatumParticleLaw x N t).real
        {Z : Config N |
          variantDatumLogLikelihood x N choice t Z ≤ threshold} := by
  unfold variantDatumEventProbability variantDatumParticleLaw
    variantDatumLogLikelihood fixedEventProbability
  rw [hx.initial_eq N hN]

lemma variantDatumEventSupProbability_eq (x : VariantDatumRaw) (T : ℝ)
    (N : ℕ) (choice : FixedQChoice) (threshold : ℝ) :
    variantDatumEventSupProbability x T N choice threshold =
      sSup (Set.range (fun t : fixedMidTimeInterval T =>
        variantDatumEventProbability x N choice t.1 threshold)) :=
  rfl

/-! ## Headline statements of `prop:variant` (TeX 2898–2911) -/

/-- **OPEN analytic statement — part (i) of `prop:variant` (TeX
2899–2902).**

Let `χ_*` be a tail cutoff, `1 < α_N ≤ 2` for all `N ≥ 2` with
`α_N → 2`, and `ρ_N ≥ 0` with `ρ_N → 0`.  Then there exist a time
`T > 0`, one fixed smooth datum `x` as in Theorem 14 (`theo:fixed`) for
the `K_N` systems — its initial density is independent of `N`; its
`N`-indexed profile and flow solve the Vlasov and Newton equations with
`K_N` — and a strictly increasing subsequence of indices `≥ 2` along
which `‖F_T - Q_T‖_TV → 1`, simultaneously for both choices of the
reference law `Q_t` of TeX 2485–2489.  (TeX: "some fixed smooth datum as
in Theorem 14 gives `‖F_T − Q_T‖_TV → 1` along a subsequence for some
`T > 0`.")  The condition `subseq j ≥ 2` is a harmless normalization
(discarding finitely many terms does not change the limit). -/
theorem theorem_variant_tv
    (χ : ℝ → ℝ) (hχ : VariantTailCutoff χ)
    (α ρ : ℕ → ℝ)
    (hα_range : ∀ N : ℕ, 2 ≤ N → 1 < α N ∧ α N ≤ 2)
    (hρ_nonneg : ∀ N : ℕ, 2 ≤ N → 0 ≤ ρ N)
    (hα_lim : Tendsto α atTop (𝓝 2))
    (hρ_lim : Tendsto ρ atTop (𝓝 0)) :
    ∃ (T : ℝ) (x : VariantDatumRaw) (subseq : ℕ → ℕ),
      0 < T ∧ IsSmoothVariantDatum T α ρ χ x ∧ StrictMono subseq ∧
      (∀ j : ℕ, 2 ≤ subseq j) ∧
      ∀ choice : FixedQChoice,
        Tendsto (fun j : ℕ => variantDatumTV x (subseq j) choice T)
          atTop (𝓝 1) := by
  sorry

/-- **OPEN analytic statement — part (ii) of `prop:variant` (TeX
2902–2904).**

Under `1 < α_N ≤ 2`, `ρ_N ≥ 0`, `ρ_N ≤ N^{-b}` and
`2 - α_N ≤ B / log N` for all `N ≥ 2`, with `b > 0` and `B > 0`, the
finite-regularity assertion `eq:fixed` of Theorem 14 holds for the
`K_N` systems: for every integer `M ≥ 6` and real `P ≥ 1` there exist
`C > 0`, `T > 0`, one fixed finite-regularity datum `x` (initial
density independent of `N`, `C^M` and rapidly decaying uniformly for
`N ≥ 2`) and a threshold `N₀ ≥ 2` such that for all `N ≥ N₀` and both
choices of `Q_t`,
`sup_{T/2≤t≤T} F_t{Λ_t ≤ P log N} ≤ C N^{-P}`.

The quantitative assumptions imply `α_N → 2` and `ρ_N → 0`; they need
not be repeated as separate hypotheses.  The exponent minimum used in
the proof is `variantMinExponent`, with the terms `log(1/ρ_N)` and
`1/(2 - α_N)` omitted when `ρ_N = 0` or `α_N = 2` respectively. -/
theorem theorem_variant_finite
    (χ : ℝ → ℝ) (hχ : VariantTailCutoff χ)
    (α ρ : ℕ → ℝ)
    (hα_range : ∀ N : ℕ, 2 ≤ N → 1 < α N ∧ α N ≤ 2)
    (hρ_nonneg : ∀ N : ℕ, 2 ≤ N → 0 ≤ ρ N)
    (b B : ℝ) (hb : 0 < b) (hB : 0 < B)
    (hρ_bound : ∀ N : ℕ, 2 ≤ N → ρ N ≤ (N : ℝ) ^ (-b))
    (hα_bound : ∀ N : ℕ, 2 ≤ N → 2 - α N ≤ B / Real.log (N : ℝ))
    (M : ℕ) (hM : 6 ≤ M) (P : ℝ) (hP : 1 ≤ P) :
    ∃ (T C : ℝ) (x : VariantDatumRaw) (N₀ : ℕ),
      0 < C ∧ IsFiniteVariantDatum M T α ρ χ x ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        variantDatumEventSupProbability x T N choice (P * Real.log (N : ℝ)) ≤
          C * (N : ℝ) ^ (-P) := by
  sorry

/-- **OPEN analytic statement — part (iii) of `prop:variant` (TeX
2904–2911).**

For fixed `2 < α < 3` and no cutoff (`ρ_N = 0`, so `K_N = K_α` is the
original Riesz kernel), there exist a fixed smooth datum `x`, constants
`c, C, T > 0` and a threshold `N₀ ≥ 2` such that, for all `N ≥ N₀` and
both choices of `Q_t`,
`sup_{T/2≤t≤T} F_t{Λ_t ≤ exp(c L_N)} ≤ C exp(-exp(c L_N))`,
with `L_N = log N / log(2 + log N)`.  The threshold `N₀ ≥ 2` makes both
`L_N` and the particle system well-defined. -/
theorem theorem_variant_supercritical
    (χ : ℝ → ℝ) (hχ : VariantTailCutoff χ)
    {α : ℝ} (hα : 2 < α ∧ α < 3) :
    ∃ (T c C : ℝ) (x : VariantDatumRaw) (N₀ : ℕ),
      0 < T ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
      IsSmoothVariantDatum T (fun _ : ℕ => α) (fun _ : ℕ => 0) χ x ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        variantDatumEventSupProbability x T N choice
            (Real.exp (c * fixedLN N)) ≤
          C * Real.exp (-Real.exp (c * fixedLN N)) := by
  sorry

end RieszChaos
