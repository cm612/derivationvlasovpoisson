module

public import RieszChaos.ProofsB.StrongProfile.SFClassical
public import RieszChaos.ProofsB.StrongProfile.SFDensityDiff
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dilation symmetry of the 3D Riesz–Vlasov equation: definitions and core identities

The interval-length gap for `StrongProfile`: the local classical solution of
`SFClassical.lean` lives on `[0, spTau]` with `spTau ≤ 1/4`, while a profile on
the strip `[0, T + 1]` needs length `T + 1 > 1`.  This file records the exact
mass-preserving dilation map of the Riesz–Vlasov equation: for `μ > 0`,

* `ν = spDilV α μ = μ ^ (-(α - 1) / 2)`  (velocity dilation),
* `λ = spDilT α μ = μ ^ ((α + 1) / 2)`  (time dilation),
* `A = spDilA α μ = μ ^ ((9 - 3 α) / 2)` (amplitude),

and `spDil α μ f t (x, v) = A * f (λ * t) (μ • x, ν • v)`.  The exponents are
those for which the Riesz kernel `K_α(x) = |x|^{-(1+α)} x` of degree `-α` and
the Vlasov equation are invariant and the total mass is preserved
(`A * μ^{-3} * ν^{-3} = 1`); the field transforms as
`E_g(t, x) = μ ^ α • E_f(λ * t, μ • x)`.

The file proves:

* kernel homogeneity `rieszKernel α (μ • x) = μ^{-α} • rieszKernel α x`;
* phase-space and `ℝ³` scalar change of variables;
* density and field scaling identities;
* mass preservation and Gaussian decay preservation.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-- Velocity dilation factor `ν = μ ^ (-(α - 1) / 2)`. -/
noncomputable def spDilV (α μ : ℝ) : ℝ := μ ^ (-(α - 1) / 2)

/-- Time dilation factor `λ = μ ^ ((α + 1) / 2)`. -/
noncomputable def spDilT (α μ : ℝ) : ℝ := μ ^ ((α + 1) / 2)

/-- Amplitude factor `A = μ ^ ((9 - 3 α) / 2)`. -/
noncomputable def spDilA (α μ : ℝ) : ℝ := μ ^ ((9 - 3 * α) / 2)

/-- The mass-preserving Riesz–Vlasov dilation of a phase-space density `f`.
Space is stretched by `μ`, velocity by `ν = μ ^ (-(α - 1) / 2)`, time by
`λ = μ ^ ((α + 1) / 2)`, and the amplitude multiplied by
`A = μ ^ ((9 - 3 α) / 2)`. -/
noncomputable def spDil (α μ : ℝ) (f : ℝ → Phase → ℝ) : ℝ → Phase → ℝ :=
  fun t z => spDilA α μ * f (spDilT α μ * t) (μ • z.1, spDilV α μ • z.2)

/-- The dilated spatial field `E_g(t, x) = μ ^ α • E_f(λ * t, μ • x)`. -/
noncomputable def spDilField (α μ : ℝ) (E : ℝ → Pos → Pos) : ℝ → Pos → Pos :=
  fun t x => (μ ^ α) • E (spDilT α μ * t) (μ • x)

lemma spDilV_pos {α μ : ℝ} (hμ : 0 < μ) : 0 < spDilV α μ :=
  Real.rpow_pos_of_pos hμ _

lemma spDilT_pos {α μ : ℝ} (hμ : 0 < μ) : 0 < spDilT α μ :=
  Real.rpow_pos_of_pos hμ _

lemma spDilA_pos {α μ : ℝ} (hμ : 0 < μ) : 0 < spDilA α μ :=
  Real.rpow_pos_of_pos hμ _

/-- The time–velocity relation `λ * ν = μ`. -/
lemma spDilT_mul_spDilV {α μ : ℝ} (hμ : 0 < μ) :
    spDilT α μ * spDilV α μ = μ := by
  unfold spDilT spDilV
  rw [← Real.rpow_add hμ]
  have h : (α + 1) / 2 + -(α - 1) / 2 = 1 := by ring
  rw [h, Real.rpow_one]

/-- The field relation `ν * μ ^ α = λ`. -/
lemma spDilV_mul_rpow {α μ : ℝ} (hμ : 0 < μ) :
    spDilV α μ * μ ^ α = spDilT α μ := by
  unfold spDilT spDilV
  rw [← Real.rpow_add hμ]
  congr 1
  ring

/-- The Riesz kernel is homogeneous of degree `-α` for positive dilations:
`K_α(μ • x) = μ ^ (-α) • K_α(x)`. -/
lemma rieszKernel_smul {α μ : ℝ} (hμ : 0 < μ) (x : Pos) :
    rieszKernel α (μ • x) = (μ ^ (-α)) • rieszKernel α x := by
  by_cases hx : x = 0
  · subst hx
    simp [rieszKernel_zero]
  · have hμx : μ • x ≠ 0 := by
      intro h
      have h' := congrArg (fun y : Pos => μ⁻¹ • y) h
      simp only [smul_zero] at h'
      rw [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul] at h'
      exact hx h'
    rw [rieszKernel_of_ne_zero α hμx, rieszKernel_of_ne_zero α hx]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ, Real.mul_rpow hμ.le (norm_nonneg x)]
    rw [smul_smul, smul_smul]
    congr 1
    have hμexp : μ ^ (-(1 + α)) * μ = μ ^ (-α) := by
      calc μ ^ (-(1 + α)) * μ
          = μ ^ (-(1 + α)) * μ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = μ ^ (-(1 + α) + 1) := (Real.rpow_add hμ _ _).symm
        _ = μ ^ (-α) := by congr 1; ring
    calc μ ^ (-(1 + α)) * ‖x‖ ^ (-(1 + α)) * μ
        = (μ ^ (-(1 + α)) * μ) * ‖x‖ ^ (-(1 + α)) := by ring
      _ = μ ^ (-α) * ‖x‖ ^ (-(1 + α)) := by rw [hμexp]


/-! ## Scalar change of variables on `Pos = ℝ³` -/

lemma pos_finrank : Module.finrank ℝ Pos = 3 := by
  simp [Pos]

/-- Convert a natural power to a real power (used to match `Real.rpow_mul`). -/
lemma rpow_nat_eq_rpow (x : ℝ) (n : ℕ) : x ^ n = x ^ (n : ℝ) :=
  (Real.rpow_natCast x n).symm

lemma integral_comp_smul_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Pos → F) {R : ℝ} (hR : 0 < R) :
    (∫ x : Pos, h (R • x)) = (R ^ 3)⁻¹ • (∫ x : Pos, h x) := by
  rw [Measure.integral_comp_smul, pos_finrank]
  rw [abs_of_pos (inv_pos.mpr (pow_pos hR 3))]

/-- The `ℝ³`-scalar change of variables in the form used for densities. -/
lemma integral_comp_smul_pos_real (h : Pos → ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ x : Pos, h (R • x)) = (R ^ 3)⁻¹ * (∫ x : Pos, h x) := by
  simpa [smul_eq_mul] using integral_comp_smul_pos (F := ℝ) h hR

/-! ## The full phase dilation -/

/-- The linear phase dilation `(x, v) ↦ (μ • x, ν • v)`. -/
noncomputable def dilLin (μ ν : ℝ) : Phase → Phase := fun z => (μ • z.1, ν • z.2)

lemma measurable_dilLin (μ ν : ℝ) : Measurable (dilLin μ ν) := by
  unfold dilLin
  fun_prop

lemma map_dilLin_volume {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    Measure.map (dilLin μ ν) (volume : Measure Phase)
      = ENNReal.ofReal (((μ ^ 3)⁻¹) * ((ν ^ 3)⁻¹)) • (volume : Measure Phase) := by
  have h1 : (volume : Measure Phase) = (volume : Measure Pos).prod (volume : Measure Pos) :=
    Measure.volume_eq_prod Pos Pos
  have h2 : dilLin μ ν = Prod.map (fun x : Pos => μ • x) (fun v : Pos => ν • v) := rfl
  rw [h1, h2]
  rw [← Measure.map_prod_map (volume : Measure Pos) (volume : Measure Pos)
    (measurable_const_smul μ) (measurable_const_smul ν)]
  rw [Measure.map_addHaar_smul (volume : Measure Pos) hμ.ne',
    Measure.map_addHaar_smul (volume : Measure Pos) hν.ne']
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  rw [← Measure.volume_eq_prod Pos Pos]
  rw [pos_finrank]
  congr 2
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_pos (inv_pos.mpr (pow_pos hμ 3)),
    abs_of_pos (inv_pos.mpr (pow_pos hν 3))]

lemma integrable_dil {h : Phase → ℝ} (hh : Integrable h) {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    Integrable (fun z : Phase => h (dilLin μ ν z)) := by
  have hmap := map_dilLin_volume hμ hν
  set c : ℝ≥0∞ := ENNReal.ofReal (((μ ^ 3)⁻¹) * ((ν ^ 3)⁻¹))
  have hc0 : c ≠ 0 := by
    apply ENNReal.ofReal_ne_zero_iff.mpr
    have hμ3 : μ ^ 3 ≠ 0 := pow_ne_zero 3 hμ.ne'
    have hν3 : ν ^ 3 ≠ 0 := pow_ne_zero 3 hν.ne'
    positivity
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hh' : Integrable h ((volume : Measure Phase).map (dilLin μ ν)) := by
    rw [hmap]
    exact (integrable_smul_measure hc0 hctop).2 hh
  have hL : AEMeasurable (dilLin μ ν) (volume : Measure Phase) :=
    (measurable_dilLin μ ν).aemeasurable
  exact (integrable_map_measure hh'.aestronglyMeasurable hL).mp hh'

lemma integral_dil {h : Phase → ℝ} (hh : Integrable h) {μ ν : ℝ} (hμ : 0 < μ) (hν : 0 < ν) :
    (∫ z : Phase, h (dilLin μ ν z)) =
      ((μ ^ 3)⁻¹ * (ν ^ 3)⁻¹) * (∫ z : Phase, h z) := by
  have hmap := map_dilLin_volume hμ hν
  have hL : AEMeasurable (dilLin μ ν) (volume : Measure Phase) :=
    (measurable_dilLin μ ν).aemeasurable
  have hh' : AEStronglyMeasurable h ((volume : Measure Phase).map (dilLin μ ν)) := by
    rw [hmap]
    exact hh.aestronglyMeasurable.smul_measure _
  have hint := MeasureTheory.integral_map hL hh'
  rw [hmap] at hint
  rw [← hint, MeasureTheory.integral_smul_measure]
  simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (μ ^ 3)⁻¹ * (ν ^ 3)⁻¹)]

/-! ## The amplitude relations in the forms used below -/

lemma spDilA_mul_mass_nat {α μ : ℝ} (hμ : 0 < μ) :
    spDilA α μ * (μ ^ 3)⁻¹ * (spDilV α μ ^ 3)⁻¹ = 1 := by
  have h1 : (μ ^ (-(α - 1) / 2)) ^ (3 : ℕ) = μ ^ ((-(α - 1) / 2) * (3 : ℝ)) := by
    rw [rpow_nat_eq_rpow]
    exact (Real.rpow_mul hμ.le _ _).symm
  have h2 : μ ^ (3 : ℕ) = μ ^ (3 : ℝ) := rpow_nat_eq_rpow μ 3
  unfold spDilA spDilV
  rw [h1, h2]
  rw [← Real.rpow_neg hμ.le (3 : ℝ),
    ← Real.rpow_neg hμ.le (((-(α - 1) / 2) * (3 : ℝ)))]
  rw [← Real.rpow_add hμ, ← Real.rpow_add hμ]
  have h : (9 - 3 * α) / 2 + -(3 : ℝ) + -((-(α - 1) / 2) * (3 : ℝ)) = 0 := by ring
  rw [h, Real.rpow_zero]

lemma spDilA_mul_field_mass {α μ : ℝ} (hμ : 0 < μ) :
    spDilA α μ * (spDilV α μ ^ 3)⁻¹ * μ ^ (α - 3) = μ ^ α := by
  have h1 : (μ ^ (-(α - 1) / 2)) ^ (3 : ℕ) = μ ^ ((-(α - 1) / 2) * (3 : ℝ)) := by
    rw [rpow_nat_eq_rpow]
    exact (Real.rpow_mul hμ.le _ _).symm
  unfold spDilA spDilV
  rw [h1, ← Real.rpow_neg hμ.le (((-(α - 1) / 2) * (3 : ℝ)))]
  rw [← Real.rpow_add hμ, ← Real.rpow_add hμ]
  congr 1
  ring

/-! ## Density and field scaling -/

/-- Scaling of the spatial density:
`ρ_{spDil f}(t, x) = A * ν^{-3} * ρ_f(λ t, μ x)`. -/
lemma spatialDensity_spDil {α μ : ℝ} (hμ : 0 < μ) {f : ℝ → Phase → ℝ}
    {t : ℝ} (x : Pos) :
    spatialDensity (spDil α μ f) t x =
      spDilA α μ * (spDilV α μ ^ 3)⁻¹ *
        spatialDensity f (spDilT α μ * t) (μ • x) := by
  have hν : 0 < spDilV α μ := spDilV_pos hμ
  have hfun : (fun v : Pos => spDil α μ f t (x, v)) =
      fun v : Pos => spDilA α μ * f (spDilT α μ * t) (μ • x, spDilV α μ • v) := rfl
  rw [spatialDensity, hfun, MeasureTheory.integral_const_mul]
  rw [integral_comp_smul_pos_real (fun w : Pos => f (spDilT α μ * t) (μ • x, w)) hν]
  rw [spatialDensity]
  ring

lemma profileTimeInterval_sub_one (τ : ℝ) :
    profileTimeInterval (τ - 1) = Set.Icc 0 τ := by
  unfold profileTimeInterval
  congr 2
  ring

lemma htime_mem {α μ τ t : ℝ} (hμ : 0 < μ)
    (ht : t ∈ Set.Icc 0 (τ / spDilT α μ)) :
    spDilT α μ * t ∈ profileTimeInterval (τ - 1) := by
  rw [profileTimeInterval_sub_one]
  have hlam : 0 < spDilT α μ := spDilT_pos hμ
  refine ⟨mul_nonneg hlam.le ht.1, ?_⟩
  calc spDilT α μ * t ≤ spDilT α μ * (τ / spDilT α μ) :=
        mul_le_mul_of_nonneg_left ht.2 hlam.le
    _ = τ := by field_simp

/-- Kernel covariance under the spatial dilation:
`K_α(x - y) = μ^α • K_α(μ x - μ y)`. -/
lemma rieszKernel_spatial_dil {α μ : ℝ} (hμ : 0 < μ) (x y : Pos) :
    rieszKernel α (x - y) = (μ ^ α) • rieszKernel α (μ • x - μ • y) := by
  have hsub : μ • x - μ • y = μ • (x - y) := by rw [smul_sub]
  rw [hsub, rieszKernel_smul hμ, smul_smul, ← Real.rpow_add hμ]
  rw [show α + -α = 0 by ring, Real.rpow_zero, one_smul]

/-- Pointwise rewritten integrand of the dilated field. -/
lemma fieldIntegrand_spDil {α μ τ : ℝ} (hμ : 0 < μ) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVlasovOnInterval α (τ - 1) f)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (τ / spDilT α μ)) (x : Pos) :
    (fun y : Pos => spatialDensity (spDil α μ f) t y • rieszKernel α (x - y)) =
      fun y : Pos => (spDilA α μ * (spDilV α μ ^ 3)⁻¹ * μ ^ α) •
        (spatialDensity f (spDilT α μ * t) (μ • y) •
          rieszKernel α (μ • x - μ • y)) := by
  funext y
  rw [spatialDensity_spDil (t := t) hμ y]
  rw [rieszKernel_spatial_dil hμ x y]
  set c := spDilA α μ * (spDilV α μ ^ 3)⁻¹
  set ρ := spatialDensity f (spDilT α μ * t) (μ • y)
  set K := rieszKernel α (μ • x - μ • y)
  calc (c * ρ) • (μ ^ α • K)
      = ((c * ρ) * μ ^ α) • K := smul_smul _ _ _
    _ = ((c * μ ^ α) * ρ) • K := by congr 1; ring
    _ = (c * μ ^ α) • (ρ • K) := (smul_smul _ _ _).symm

/-- Integrability of the Riesz field convolution of the dilated density. -/
lemma field_integrable_spDil {α μ τ : ℝ} (hμ : 0 < μ) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVlasovOnInterval α (τ - 1) f)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (τ / spDilT α μ)) (x : Pos) :
    Integrable (fun y : Pos =>
      spatialDensity (spDil α μ f) t y • rieszKernel α (x - y)) := by
  have hlamt := htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
  have hH : Integrable (fun u : Pos =>
      spatialDensity f (spDilT α μ * t) u • rieszKernel α (μ • x - u)) :=
    hf.field_integrable (spDilT α μ * t) hlamt (μ • x)
  have hHcomp : Integrable (fun y : Pos =>
      spatialDensity f (spDilT α μ * t) (μ • y) •
        rieszKernel α (μ • x - μ • y)) := by
    have := hH.comp_smul (R := μ) hμ.ne'
    simpa [Function.comp_def] using this
  rw [fieldIntegrand_spDil hμ hf ht x]
  exact hHcomp.smul (spDilA α μ * (spDilV α μ ^ 3)⁻¹ * μ ^ α)

/-- Scaling of the Riesz field:
`E_{spDil f}(t, x) = μ^α • E_f(λ t, μ x)`. -/
lemma rieszField_spDil {α μ τ : ℝ} (hμ : 0 < μ) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVlasovOnInterval α (τ - 1) f)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (τ / spDilT α μ)) (x : Pos) :
    rieszField α (spDil α μ f) t x =
      (μ ^ α) • rieszField α f (spDilT α μ * t) (μ • x) := by
  have hlamt := htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
  have hH : Integrable (fun u : Pos =>
      spatialDensity f (spDilT α μ * t) u • rieszKernel α (μ • x - u)) :=
    hf.field_integrable (spDilT α μ * t) hlamt (μ • x)
  have hHcomp : Integrable (fun y : Pos =>
      spatialDensity f (spDilT α μ * t) (μ • y) •
        rieszKernel α (μ • x - μ • y)) := by
    have := hH.comp_smul (R := μ) hμ.ne'
    simpa [Function.comp_def] using this
  rw [rieszField, fieldIntegrand_spDil hμ hf ht x]
  have hint : (∫ y : Pos, (spDilA α μ * (spDilV α μ ^ 3)⁻¹ * μ ^ α) •
        (spatialDensity f (spDilT α μ * t) (μ • y) • rieszKernel α (μ • x - μ • y))) =
      (spDilA α μ * (spDilV α μ ^ 3)⁻¹ * μ ^ α) •
        (∫ y : Pos, spatialDensity f (spDilT α μ * t) (μ • y) •
          rieszKernel α (μ • x - μ • y)) :=
    MeasureTheory.integral_smul _ _
  rw [hint]
  have hscal : (∫ y : Pos, spatialDensity f (spDilT α μ * t) (μ • y) •
      rieszKernel α (μ • x - μ • y)) =
      (μ ^ 3)⁻¹ • rieszField α f (spDilT α μ * t) (μ • x) := by
    rw [rieszField]
    exact integral_comp_smul_pos (F := Pos)
      (fun u : Pos => spatialDensity f (spDilT α μ * t) u •
        rieszKernel α (μ • x - u)) hμ
  rw [hscal, smul_smul]
  have hcoef : spDilA α μ * (spDilV α μ ^ 3)⁻¹ * μ ^ α * (μ ^ 3)⁻¹ = μ ^ α := by
    have hsub : μ ^ α * (μ ^ 3)⁻¹ = μ ^ (α - 3) := by
      rw [rpow_nat_eq_rpow μ 3, ← Real.rpow_neg hμ.le ((3 : ℕ) : ℝ), ← Real.rpow_add hμ]
      congr 1
    calc spDilA α μ * (spDilV α μ ^ 3)⁻¹ * μ ^ α * (μ ^ 3)⁻¹
        = spDilA α μ * (spDilV α μ ^ 3)⁻¹ * (μ ^ α * (μ ^ 3)⁻¹) := by ring
      _ = spDilA α μ * (spDilV α μ ^ 3)⁻¹ * μ ^ (α - 3) := by rw [hsub]
      _ = μ ^ α := spDilA_mul_field_mass hμ
  rw [hcoef]

/-! ## Positivity, mass and Gaussian decay -/

lemma spDil_mass {α μ : ℝ} (hμ : 0 < μ) {f : ℝ → Phase → ℝ}
    (hint : Integrable (f 0)) (hmass : (∫ z : Phase, f 0 z) = 1) :
    (∫ z : Phase, spDil α μ f 0 z) = 1 := by
  have hν : 0 < spDilV α μ := spDilV_pos hμ
  have hfun : (fun z : Phase => spDil α μ f 0 z) =
      fun z : Phase => spDilA α μ * f 0 (dilLin μ (spDilV α μ) z) := by
    funext z
    unfold spDil
    rw [mul_zero]
    rfl
  rw [hfun, MeasureTheory.integral_const_mul]
  rw [integral_dil hint hμ hν]
  rw [hmass]
  have hmul := spDilA_mul_mass_nat (α := α) hμ
  calc spDilA α μ * ((μ ^ 3)⁻¹ * (spDilV α μ ^ 3)⁻¹ * 1)
      = (spDilA α μ * (μ ^ 3)⁻¹ * (spDilV α μ ^ 3)⁻¹) := by ring
    _ = 1 := hmul

/-- Gaussian pointwise bound preservation under dilation. -/
lemma spDil_gaussian {α μ τ C c : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C) (hc : 0 ≤ c)
    {f : ℝ → Phase → ℝ}
    (hbound : ∀ t ∈ Set.Icc 0 τ, ∀ z : Phase,
      ‖f t z‖ ≤ C * Real.exp (-c * phaseNormSq z))
    {t : ℝ} (ht : t ∈ Set.Icc 0 (τ / spDilT α μ)) (z : Phase) :
    ‖spDil α μ f t z‖ ≤
      (spDilA α μ * C) * Real.exp (-(c * min (μ ^ 2) (spDilV α μ ^ 2)) * phaseNormSq z) := by
  have hlam : 0 < spDilT α μ := spDilT_pos hμ
  have hnu : 0 < spDilV α μ := spDilV_pos hμ
  have hlamt := htime_mem (α := α) (μ := μ) (τ := τ) (t := t) hμ ht
  rw [profileTimeInterval_sub_one] at hlamt
  have hb := hbound (spDilT α μ * t) hlamt (μ • z.1, spDilV α μ • z.2)
  have hA : 0 ≤ spDilA α μ := (spDilA_pos hμ).le
  have hQ : min (μ ^ 2) (spDilV α μ ^ 2) * phaseNormSq z ≤
      phaseNormSq (μ • z.1, spDilV α μ • z.2) := by
    rw [phaseNormSq_def, phaseNormSq_def]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hμ, abs_of_pos hnu]
    have hm1 : min (μ ^ 2) (spDilV α μ ^ 2) ≤ μ ^ 2 := min_le_left _ _
    have hm2 : min (μ ^ 2) (spDilV α μ ^ 2) ≤ spDilV α μ ^ 2 := min_le_right _ _
    nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖, norm_nonneg z.1, norm_nonneg z.2]
  have hexp : Real.exp (-c * phaseNormSq (μ • z.1, spDilV α μ • z.2)) ≤
      Real.exp (-(c * min (μ ^ 2) (spDilV α μ ^ 2)) * phaseNormSq z) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hQ hc
    linarith
  calc ‖spDil α μ f t z‖
      = spDilA α μ * ‖f (spDilT α μ * t) (μ • z.1, spDilV α μ • z.2)‖ := by
        unfold spDil
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (spDilA_pos hμ), Real.norm_eq_abs]
    _ ≤ spDilA α μ * (C * Real.exp (-c * phaseNormSq (μ • z.1, spDilV α μ • z.2))) :=
        mul_le_mul_of_nonneg_left hb hA
    _ = (spDilA α μ * C) * Real.exp (-c * phaseNormSq (μ • z.1, spDilV α μ • z.2)) := by ring
    _ ≤ (spDilA α μ * C) * Real.exp (-(c * min (μ ^ 2) (spDilV α μ ^ 2)) * phaseNormSq z) := by
        gcongr


end RieszChaos.I1
