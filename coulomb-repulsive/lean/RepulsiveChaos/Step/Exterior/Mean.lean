module
public import RepulsiveChaos.Step.Exterior.Kernel

/-! # Exterior step, E1: one-row mean, second moment and cross moment.

For the one-particle law `phaseLaw f t` (the factor of `productLaw f t N`) and its spatial
density `ρ`, the row kernel `nearCut` is integrated against `ρ`. Constants: `rhoBound`
bounds `ρ` uniformly. -/

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory Set
open scoped ENNReal

/-- The one-particle phase law `f_t dz`, the factor of `productLaw f t N`. -/
noncomputable def phaseLaw (f : ℝ → Phase → ℝ) (t : ℝ) : Measure Phase :=
  volume.withDensity (fun z => ENNReal.ofReal (f t z))

/-- Uniform bound on the spatial density `ρ(x) = ∫ f(x,v) dv`. -/
noncomputable def rhoBound (Cd cd : ℝ) : ℝ := Cd * ∫ v : Pos, Real.exp (-cd * ‖v‖)

section
variable {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

lemma phaseLaw_integral (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Phase → E) :
    ∫ w, g w ∂(phaseLaw f t) = ∫ w, f t w • g w := by
  unfold phaseLaw
  have hm : Measurable (fun z => ENNReal.ofReal (f t z)) :=
    ENNReal.measurable_ofReal.comp (density_continuous hf ht).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (hf.positive t ht z).le]

lemma spatial_nonneg (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) :
    0 ≤ CoulombCutoff.spatialDensity f t x :=
  integral_nonneg fun v => (hf.positive t ht (x, v)).le

lemma spatial_le (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) :
    CoulombCutoff.spatialDensity f t x ≤ rhoBound Cd cd := by
  unfold CoulombCutoff.spatialDensity rhoBound
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => (hf.positive t ht (x, v)).le)
    ((expNorm_integrable hf.c_pos).const_mul Cd) (Filter.Eventually.of_forall fun v => ?_)
  have h := (density_bound hf ht (x, v)).2
  dsimp only at h
  have hle : Real.exp (-cd * (‖x‖ + ‖v‖)) ≤ Real.exp (-cd * ‖v‖) := by
    apply Real.exp_le_exp.mpr
    nlinarith [norm_nonneg x, hf.c_pos]
  exact h.trans (mul_le_mul_of_nonneg_left hle hf.C_pos.le)

lemma spatial_integrable (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) :
    Integrable (CoulombCutoff.spatialDensity f t) := by
  have hint : Integrable (f t) (volume.prod volume : Measure (Pos × Pos)) := by
    rw [← Measure.volume_eq_prod]; exact (hf.probability t ht).1
  exact hint.integral_prod_left

lemma spatial_integral (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) :
    ∫ x : Pos, CoulombCutoff.spatialDensity f t x = 1 := by
  have hint : Integrable (f t) (volume.prod volume : Measure (Pos × Pos)) := by
    rw [← Measure.volume_eq_prod]; exact (hf.probability t ht).1
  have h1 : ∫ z : Phase, f t z ∂(volume.prod volume : Measure (Pos × Pos)) = 1 := by
    rw [← Measure.volume_eq_prod]; exact (hf.probability t ht).2
  rw [← h1]
  exact (integral_prod (f t) hint).symm

lemma spatial_measurable (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) :
    Measurable (CoulombCutoff.spatialDensity f t) := by
  have hc : Continuous (fun p : Pos × Pos => f t p) := density_continuous hf ht
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))).measurable

/-- Mean over one row: `∫ g(y - w.1) dμ(w) = ∫ ρ(x) g(y - x) dx` for bounded measurable `g`. -/
lemma phaseLaw_mean (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
    (y : Pos) {g : Pos → E} (hgm : Measurable g) {B : ℝ} (hgB : ∀ z, ‖g z‖ ≤ B) :
    ∫ w : Phase, g (y - w.1) ∂(phaseLaw f t) =
      ∫ x : Pos, CoulombCutoff.spatialDensity f t x • g (y - x) := by
  rw [phaseLaw_integral hf ht]
  have hfi : Integrable (f t) (volume : Measure Phase) := (hf.probability t ht).1
  have hmeas : Measurable (fun w : Phase => f t w • g (y - w.1)) :=
    (density_continuous hf ht).measurable.smul (hgm.comp (measurable_const.sub measurable_fst))
  have hint : Integrable (fun w : Phase => f t w • g (y - w.1)) (volume : Measure Phase) := by
    refine Integrable.mono' (hfi.norm.const_mul B) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    have hw := (hf.positive t ht w).le
    calc ‖f t w • g (y - w.1)‖ = f t w * ‖g (y - w.1)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
      _ ≤ f t w * B := mul_le_mul_of_nonneg_left (hgB _) hw
      _ = B * ‖f t w‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hw]; ring
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [CoulombCutoff.spatialDensity]
  rw [integral_smul_const]

/-- General mean over the phase law: `∫ F(w.1) dμ(w) = ∫ ρ(x) F(x) dx` for bounded `F`. -/
lemma phaseLaw_fun (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [CompleteSpace E] [SecondCountableTopology E] {F : Pos → E} (hFm : Measurable F)
    {B : ℝ} (hFB : ∀ x, ‖F x‖ ≤ B) :
    ∫ w : Phase, F w.1 ∂(phaseLaw f t) = ∫ x : Pos, CoulombCutoff.spatialDensity f t x • F x := by
  have h := phaseLaw_mean (f := f) hf ht (0 : Pos) (g := fun z => F (-z)) (hFm.comp measurable_neg)
    (B := B) (fun z => by simpa using hFB (-z))
  simp only [zero_sub, neg_neg] at h
  exact h

/-- Measurability of the Coulomb-core force. -/
lemma measurable_coreForce (ε σ : ℝ) : Measurable (coreForce ε σ) := by
  unfold coreForce
  refine Measurable.ite (measurableSet_singleton (0 : Pos)) measurable_const ?_
  refine Measurable.ite (measurableSet_le measurable_const measurable_norm) ?_ ?_
  · unfold CoulombCutoff.coulombKernel
    fun_prop
  · fun_prop

/-- Measurability of the cut kernel. -/
lemma measurable_nearCut {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (ε σ r : ℝ) :
    Measurable (nearCut χ ε σ r) := by
  unfold nearCut radialForce
  refine (measurable_coreForce ε σ).sub ?_
  exact ((hχ.smooth.continuous.measurable.comp (measurable_norm.div_const r)).smul
    (measurable_coreForce ε σ))

/-- Uniform bound on the cut kernel, `‖nearCut z‖ ≤ (‖z‖²)⁻¹`. -/
lemma nearCut_le_coul {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r)
    (z : Pos) : ‖nearCut χ ε σ r z‖ ≤ (‖z‖ ^ 2)⁻¹ :=
  (nearCut_norm_le hχ hr hr0 z).trans (by
    split_ifs
    · exact le_rfl
    · exact inv_nonneg.2 (by positivity))

/-- The cut kernel is bounded by `(r²)⁻¹`. -/
lemma nearCut_le_const {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r)
    (z : Pos) : ‖nearCut χ ε σ r z‖ ≤ (r ^ 2)⁻¹ := by
  refine (nearCut_norm_le hχ hr hr0 z).trans ?_
  split_ifs with h
  · exact inv_anti₀ (by positivity) (by nlinarith [norm_nonneg z])
  · positivity

/-- The Coulomb kernel times the density is integrable. -/
lemma integrable_rho_coul (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y : Pos) :
    Integrable (fun x : Pos => CoulombCutoff.spatialDensity f t x •
      CoulombCutoff.coulombKernel 1 (y - x)) := by
  have hmeas : Measurable (fun x : Pos => CoulombCutoff.spatialDensity f t x •
      CoulombCutoff.coulombKernel 1 (y - x)) :=
    (spatial_measurable hf ht).smul (by unfold CoulombCutoff.coulombKernel; fun_prop)
  have hbd : Integrable (fun x : Pos => rhoBound Cd cd * (if ‖y - x‖ ≤ 1 then (‖y - x‖ ^ 2)⁻¹ else 0)
      + CoulombCutoff.spatialDensity f t x) := by
    refine Integrable.add ?_ (spatial_integrable hf ht)
    refine Integrable.const_mul ?_ _
    have := (integrable_inv_sq_ball 1).comp_sub_left y
    exact this
  refine Integrable.mono' hbd hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (spatial_nonneg hf ht x), norm_coulomb]
  have hρ := spatial_le hf ht x
  have hρ0 := spatial_nonneg hf ht x
  have hK : 0 ≤ (‖y - x‖ ^ 2)⁻¹ := by positivity
  by_cases h1 : ‖y - x‖ ≤ 1
  · simp only [h1, ite_true]
    nlinarith [mul_le_mul_of_nonneg_right hρ hK]
  · simp only [h1, ite_false, mul_zero, zero_add]
    have hn : 1 ≤ ‖y - x‖ := le_of_lt (not_le.mp h1)
    have : (‖y - x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left this hρ0]


lemma rhoBound_nonneg {Cd cd : ℝ} (hC : 0 ≤ Cd) : 0 ≤ rhoBound Cd cd :=
  mul_nonneg hC (integral_nonneg fun v => (Real.exp_pos _).le)

/-- Integrable majorant `1{‖z‖ < R} ‖z‖⁻²`. -/
lemma integrable_inv_sq_lt (R : ℝ) :
    Integrable (fun z : Pos => if ‖z‖ < R then (‖z‖ ^ 2)⁻¹ else 0) := by
  refine Integrable.mono' (integrable_inv_sq_ball R) ?_ (Filter.Eventually.of_forall fun z => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    exact Measurable.ite (measurableSet_lt measurable_norm measurable_const)
      ((measurable_norm.pow_const 2).inv) measurable_const
  · by_cases h1 : ‖z‖ < R
    · rw [if_pos h1, if_pos h1.le, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · rw [if_neg h1, norm_zero]
      split_ifs <;> positivity

/-- The mean-bias bound: the difference between the row mean and `N⁻¹ E` is `O(N⁻¹ r)`. -/
lemma mean_bias (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) (N : ℕ) (y : Pos) :
    ‖(N : ℝ)⁻¹ • ∫ w : Phase, nearCut χ ε σ r (y - w.1) ∂(phaseLaw f t) -
        (N : ℝ)⁻¹ • CoulombCutoff.selfField 1 f t y‖ ≤
      (N : ℝ)⁻¹ * (rhoBound Cd cd * (3 * ballVol * (2 * r))) := by
  have hG := measurable_nearCut hχ ε σ r
  have hB : ∀ z, ‖nearCut χ ε σ r z‖ ≤ (r ^ 2)⁻¹ := fun z => nearCut_le_const (σ := σ) hχ hr hr0 z
  have hC : 0 ≤ Cd := hf.C_pos.le
  have hR := rhoBound_nonneg (cd := cd) hC
  have hGint : Integrable (fun x : Pos => CoulombCutoff.spatialDensity f t x •
      nearCut χ ε σ r (y - x)) := by
    refine Integrable.mono' ((spatial_integrable hf ht).mul_const ((r ^ 2)⁻¹)) ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · exact ((spatial_measurable hf ht).smul (hG.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (spatial_nonneg hf ht x)]
      exact mul_le_mul_of_nonneg_left (hB _) (spatial_nonneg hf ht x)
  have hKint := integrable_rho_coul hf ht y
  have h1 : (N : ℝ)⁻¹ • ∫ w : Phase, nearCut χ ε σ r (y - w.1) ∂(phaseLaw f t) =
      (N : ℝ)⁻¹ • ∫ x : Pos, CoulombCutoff.spatialDensity f t x • nearCut χ ε σ r (y - x) := by
    rw [phaseLaw_mean hf ht y hG (B := (r ^ 2)⁻¹) (fun z => hB z)]
  have h2 : CoulombCutoff.selfField 1 f t y = ∫ x : Pos,
      CoulombCutoff.spatialDensity f t x • CoulombCutoff.coulombKernel 1 (y - x) := rfl
  have hsub : (∫ x : Pos, CoulombCutoff.spatialDensity f t x • nearCut χ ε σ r (y - x)) -
      (∫ x : Pos, CoulombCutoff.spatialDensity f t x • CoulombCutoff.coulombKernel 1 (y - x)) =
      ∫ x : Pos, CoulombCutoff.spatialDensity f t x •
        (nearCut χ ε σ r (y - x) - CoulombCutoff.coulombKernel 1 (y - x)) := by
    rw [← integral_sub hGint hKint]
    congr 1; ext x; rw [smul_sub]
  have hexpr : (N : ℝ)⁻¹ • ∫ w : Phase, nearCut χ ε σ r (y - w.1) ∂(phaseLaw f t) -
      (N : ℝ)⁻¹ • CoulombCutoff.selfField 1 f t y =
      (N : ℝ)⁻¹ • ∫ x : Pos, CoulombCutoff.spatialDensity f t x •
        (nearCut χ ε σ r (y - x) - CoulombCutoff.coulombKernel 1 (y - x)) := by
    rw [h1, h2, ← smul_sub, hsub]
  rw [hexpr]
  set φ : Pos → ℝ := fun z => if ‖z‖ < 2 * r then (‖z‖ ^ 2)⁻¹ else 0 with hφ
  have hpt : ∀ x : Pos, ‖CoulombCutoff.spatialDensity f t x •
      (nearCut χ ε σ r (y - x) - CoulombCutoff.coulombKernel 1 (y - x))‖ ≤
      rhoBound Cd cd * φ (y - x) := by
    intro x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (spatial_nonneg hf ht x)]
    exact mul_le_mul (spatial_le hf ht x) (cut_sub_norm_le hχ hr hr0 (y - x)) (norm_nonneg _) hR
  have hφint : Integrable (fun x : Pos => rhoBound Cd cd * φ (y - x)) := by
    refine Integrable.const_mul ?_ _
    exact (integrable_inv_sq_lt (2 * r)).comp_sub_left y
  have hφle : ∫ z : Pos, φ z ≤ 3 * ballVol * (2 * r) := by
    rw [← integral_inv_sq_ball (R := 2 * r) (by linarith)]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_)
      (integrable_inv_sq_ball (2 * r)) (Filter.Eventually.of_forall fun z => ?_)
    · simp only [hφ]; split_ifs <;> positivity
    · simp only [hφ]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (le_of_lt h1) h2
      · exact inv_nonneg.2 (by positivity)
      · exact le_rfl
  calc ‖(N : ℝ)⁻¹ • ∫ x : Pos, CoulombCutoff.spatialDensity f t x •
        (nearCut χ ε σ r (y - x) - CoulombCutoff.coulombKernel 1 (y - x))‖
      = (N : ℝ)⁻¹ * ‖∫ x : Pos, CoulombCutoff.spatialDensity f t x •
        (nearCut χ ε σ r (y - x) - CoulombCutoff.coulombKernel 1 (y - x))‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ (N : ℝ)⁻¹ * ∫ x : Pos, ‖CoulombCutoff.spatialDensity f t x •
        (nearCut χ ε σ r (y - x) - CoulombCutoff.coulombKernel 1 (y - x))‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∫ x : Pos, rhoBound Cd cd * φ (y - x) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x => norm_nonneg _) hφint
          (Filter.Eventually.of_forall hpt)) (by positivity)
    _ = (N : ℝ)⁻¹ * (rhoBound Cd cd * ∫ z : Pos, φ z) := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun z : Pos => φ z)]
    _ ≤ (N : ℝ)⁻¹ * (rhoBound Cd cd * (3 * ballVol * (2 * r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφle hR) (by positivity)


/-- Second moment of one row (diagonal variance term): `∫ ‖h(y-w.1)‖² dμ ≤ ρ̄ · 3|B₁| r⁻¹`. -/
lemma second_moment (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) (y : Pos) :
    ∫ w : Phase, ‖nearCut χ ε σ r (y - w.1)‖ ^ 2 ∂(phaseLaw f t) ≤
      rhoBound Cd cd * (3 * ballVol * r⁻¹) := by
  have hG := measurable_nearCut hχ ε σ r
  have hsq : ∀ z : Pos, ‖nearCut χ ε σ r z‖ ^ 2 ≤ (if r < ‖z‖ then (‖z‖ ^ 4)⁻¹ else 0) := by
    intro z
    have h := nearCut_norm_le (σ := σ) hχ hr hr0 z
    by_cases hz : r < ‖z‖
    · rw [if_pos hz]
      rw [if_pos hz] at h
      calc ‖nearCut χ ε σ r z‖ ^ 2 ≤ ((‖z‖ ^ 2)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = (‖z‖ ^ 4)⁻¹ := by ring
    · rw [if_neg hz] at h
      rw [if_neg hz]
      have h0 : ‖nearCut χ ε σ r z‖ = 0 := le_antisymm h (norm_nonneg _)
      rw [h0]; norm_num
  have hF : Measurable (fun x : Pos => ‖nearCut χ ε σ r (y - x)‖ ^ 2) :=
    (hG.comp (measurable_const.sub measurable_id)).norm.pow_const 2
  have hFB : ∀ x : Pos, ‖‖nearCut χ ε σ r (y - x)‖ ^ 2‖ ≤ ((r ^ 2)⁻¹) ^ 2 := by
    intro x
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (nearCut_le_const hχ hr hr0 _) 2
  rw [phaseLaw_fun hf ht hF hFB]
  have hψ : Integrable (fun x : Pos => (if r < ‖y - x‖ then (‖y - x‖ ^ 4)⁻¹ else 0)) :=
    (integrable_inv_fourth_tail hr0).comp_sub_left y
  have htr := integral_sub_left_eq_self (μ := (volume : Measure Pos))
    (fun z : Pos => if r < ‖z‖ then (‖z‖ ^ 4)⁻¹ else 0) y
  calc ∫ x : Pos, CoulombCutoff.spatialDensity f t x • ‖nearCut χ ε σ r (y - x)‖ ^ 2
      ≤ ∫ x : Pos, rhoBound Cd cd * (if r < ‖y - x‖ then (‖y - x‖ ^ 4)⁻¹ else 0) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
          (hψ.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
        · show (0:ℝ) ≤ CoulombCutoff.spatialDensity f t x * ‖nearCut χ ε σ r (y - x)‖ ^ 2
          exact mul_nonneg (spatial_nonneg hf ht x) (by positivity)
        · show CoulombCutoff.spatialDensity f t x * ‖nearCut χ ε σ r (y - x)‖ ^ 2 ≤
              rhoBound Cd cd * (if r < ‖y - x‖ then (‖y - x‖ ^ 4)⁻¹ else 0)
          exact mul_le_mul (spatial_le hf ht x) (hsq _) (by positivity)
            (rhoBound_nonneg hf.C_pos.le)
    _ = rhoBound Cd cd * (3 * ballVol * r⁻¹) := by
        rw [integral_const_mul, htr, integral_inv_fourth_tail hr0]

/-- The cross majorant of two Coulomb kernels at distance `s`. -/
noncomputable def crossG (s r : ℝ) : ℝ :=
  (4 / s ^ 2) * (if r ≤ s / 2 then (r ^ 2)⁻¹ else 0) + (if s / 2 < r then (r ^ 4)⁻¹ else 0)

lemma crossG_nonneg {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) : 0 ≤ crossG s r := by
  unfold crossG
  refine add_nonneg (mul_nonneg (by positivity) ?_) ?_
  · split_ifs <;> positivity
  · split_ifs <;> positivity

lemma cross_aux {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hxy : x ≤ y) (hsum : s ≤ x + y) :
    (x ^ 2)⁻¹ * (y ^ 2)⁻¹ ≤ crossG s x := by
  have hy2 : s / 2 ≤ y := by linarith
  have hy0 : 0 < s / 2 := by positivity
  have hyinv : (y ^ 2)⁻¹ ≤ 4 / s ^ 2 := by
    have h4 : (4 : ℝ) / s ^ 2 = ((s / 2) ^ 2)⁻¹ := by field_simp; ring
    rw [h4]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hy0.le hy2 2)
  by_cases hxs : x ≤ s / 2
  · have hG : crossG s x = (4 / s ^ 2) * (x ^ 2)⁻¹ := by
      unfold crossG
      rw [if_pos hxs, if_neg (not_lt.mpr hxs), add_zero]
    rw [hG, mul_comm (4 / s ^ 2)]
    exact mul_le_mul_of_nonneg_left hyinv (by positivity)
  · push_neg at hxs
    have hG : crossG s x = (x ^ 4)⁻¹ := by
      unfold crossG
      rw [if_neg (not_le.mpr hxs), if_pos hxs, mul_zero, zero_add]
    rw [hG]
    have hxpos : 0 < x := by linarith
    calc (x ^ 2)⁻¹ * (y ^ 2)⁻¹ ≤ (x ^ 2)⁻¹ * (x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ hx hxy 2))
            (by positivity)
      _ = (x ^ 4)⁻¹ := by ring

lemma cross_pair {s x y : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : s ≤ x + y) :
    (x ^ 2)⁻¹ * (y ^ 2)⁻¹ ≤ crossG s x + crossG s y := by
  rcases le_total x y with h | h
  · exact (cross_aux hs hx h hsum).trans (le_add_of_nonneg_right (crossG_nonneg hs hy))
  · have := cross_aux hs hy h (by linarith)
    rw [mul_comm]
    exact this.trans (le_add_of_nonneg_left (crossG_nonneg hs hx))

lemma integrable_crossG {s : ℝ} (hs : 0 < s) : Integrable (fun z : Pos => crossG s ‖z‖) := by
  have h1 := (integrable_inv_sq_ball (s / 2)).const_mul (4 / s ^ 2)
  have h2 := integrable_inv_fourth_tail (r := s / 2) (by positivity)
  refine Integrable.congr (h1.add h2) (Filter.Eventually.of_forall fun z => ?_)
  simp only [crossG, Pi.add_apply]

lemma integral_crossG {s : ℝ} (hs : 0 < s) : ∫ z : Pos, crossG s ‖z‖ = 12 * ballVol / s := by
  have h1 := (integrable_inv_sq_ball (s / 2)).const_mul (4 / s ^ 2)
  have h2 := integrable_inv_fourth_tail (r := s / 2) (by positivity)
  have hc : (fun z : Pos => crossG s ‖z‖) = fun z : Pos => (4 / s ^ 2) *
      (if ‖z‖ ≤ s / 2 then (‖z‖ ^ 2)⁻¹ else 0) + (if s / 2 < ‖z‖ then (‖z‖ ^ 4)⁻¹ else 0) := rfl
  rw [hc, integral_add h1 h2, integral_const_mul, integral_inv_sq_ball (by positivity),
    integral_inv_fourth_tail (by positivity)]
  field_simp
  ring

/-- Cross moment of two rows at distance `‖a - b‖`: `∫ ‖h(a-w)‖‖h(b-w)‖ dμ ≤ ρ̄ · 24|B₁|/‖a-b‖`. -/
lemma cross_moment (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) {a b : Pos}
    (hab : a ≠ b) :
    ∫ w : Phase, ‖nearCut χ ε σ r (a - w.1)‖ * ‖nearCut χ ε σ r (b - w.1)‖ ∂(phaseLaw f t) ≤
      rhoBound Cd cd * (24 * ballVol / ‖a - b‖) := by
  have hs : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hG := measurable_nearCut hχ ε σ r
  have hB := nearCut_le_const (σ := σ) hχ hr hr0
  have hK := nearCut_le_coul (σ := σ) hχ hr hr0
  have hR := rhoBound_nonneg (cd := cd) hf.C_pos.le
  have hF : Measurable (fun x : Pos => ‖nearCut χ ε σ r (a - x)‖ * ‖nearCut χ ε σ r (b - x)‖) :=
    ((hG.comp (measurable_const.sub measurable_id)).norm).mul
      ((hG.comp (measurable_const.sub measurable_id)).norm)
  have hFB : ∀ x : Pos, ‖‖nearCut χ ε σ r (a - x)‖ * ‖nearCut χ ε σ r (b - x)‖‖ ≤
      (r ^ 2)⁻¹ * (r ^ 2)⁻¹ := by
    intro x
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (hB _) (hB _) (norm_nonneg _) (by positivity)
  rw [phaseLaw_fun hf ht hF hFB]
  have hpt : ∀ x : Pos, CoulombCutoff.spatialDensity f t x •
      (‖nearCut χ ε σ r (a - x)‖ * ‖nearCut χ ε σ r (b - x)‖) ≤
      rhoBound Cd cd * (crossG ‖a - b‖ ‖a - x‖ + crossG ‖a - b‖ ‖b - x‖) := by
    intro x
    rw [smul_eq_mul]
    have hprod : ‖nearCut χ ε σ r (a - x)‖ * ‖nearCut χ ε σ r (b - x)‖ ≤
        (‖a - x‖ ^ 2)⁻¹ * (‖b - x‖ ^ 2)⁻¹ :=
      mul_le_mul (hK _) (hK _) (norm_nonneg _) (by positivity)
    have hsum : ‖a - b‖ ≤ ‖a - x‖ + ‖b - x‖ := by
      have := norm_sub_le (a - x) (b - x)
      rwa [sub_sub_sub_cancel_right] at this
    exact mul_le_mul (spatial_le hf ht x) (hprod.trans (cross_pair hs (norm_nonneg _)
      (norm_nonneg _) hsum)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hR
  have hint1 := (integrable_crossG hs).comp_sub_left a
  have hint2 := (integrable_crossG hs).comp_sub_left b
  calc ∫ x : Pos, CoulombCutoff.spatialDensity f t x • (‖nearCut χ ε σ r (a - x)‖ *
        ‖nearCut χ ε σ r (b - x)‖)
      ≤ ∫ x : Pos, rhoBound Cd cd * (crossG ‖a - b‖ ‖a - x‖ + crossG ‖a - b‖ ‖b - x‖) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
          (((hint1.add hint2).const_mul _)) (Filter.Eventually.of_forall hpt)
        show (0:ℝ) ≤ CoulombCutoff.spatialDensity f t x *
          (‖nearCut χ ε σ r (a - x)‖ * ‖nearCut χ ε σ r (b - x)‖)
        exact mul_nonneg (spatial_nonneg hf ht x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = rhoBound Cd cd * (12 * ballVol / ‖a - b‖ + 12 * ballVol / ‖a - b‖) := by
        rw [integral_const_mul, integral_add hint1 hint2]
        congr 1
        have e1 := integral_sub_left_eq_self (μ := (volume : Measure Pos))
          (fun z : Pos => crossG ‖a - b‖ ‖z‖) a
        have e2 := integral_sub_left_eq_self (μ := (volume : Measure Pos))
          (fun z : Pos => crossG ‖a - b‖ ‖z‖) b
        rw [e1, e2, integral_crossG hs]
    _ = rhoBound Cd cd * (24 * ballVol / ‖a - b‖) := by ring

end

end RepulsiveChaos
