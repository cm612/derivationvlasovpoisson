module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.Proofs.ExtKernel
public import RepulsiveChaos.Likelihood.Identity
public import ChaosF.Section2.Virial
public import ChaosF.Setting.Sanity

/-! # Part F, Section 2: the mean-field bias of the cutoff force (`Coulomb-739.tex` L434-442, for `rate_eq_scoreSum`)

For the cutoff force `K_ε = coreForce ζ ε` and `E = K * ρ` (the uncut Coulomb field), the difference of the two mean fields
`∫ K_ε(x - z) f_t(z) dz - E_t(x)` is `O(ε²)` uniformly in `x`: the kernel `D = K_ε - K` is odd and supported in `B_ε`,
so the zeroth order term of `ρ` cancels, and the first order term is bounded by the Lipschitz constant of `ρ` times
`∫_{B_ε} |D(u)| |u| du = O(ε²)`.  Helper prefix `lk_rb_`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal
open CoulombCutoff RepulsiveChaos

/-- The density bound on a single phase-space point, in the form used for slices. -/
lemma lk_rb_point_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖f t z‖ ≤ C * Real.exp (-(c * ‖z.2‖)) := by
  have h := hf.density_derivatives t ht z 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hf.C_pos.le)
  apply Real.exp_le_exp.mpr
  nlinarith [norm_nonneg z.1, hf.c_pos]

/-- Lipschitz bound in the position of a density slice, uniformly on the unit ball. -/
lemma lk_rb_slice_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x u v : Pos) (hu : ‖u‖ ≤ 1) :
    ‖f t (x - u, v) - f t (x, v)‖ ≤ (C * Real.exp (-(c * ‖v‖))) * ‖u‖ := by
  have hS : Convex ℝ (Metric.closedBall x 1 ×ˢ ({v} : Set Pos)) :=
    (convex_closedBall x 1).prod (convex_singleton v)
  have hdiff : ∀ z ∈ Metric.closedBall x 1 ×ˢ ({v} : Set Pos), DifferentiableAt ℝ (f t) z :=
    fun z _ => ((dns_reference_slice_smooth hf.toDensData ht).differentiable (by norm_num)) z
  have hbound : ∀ z ∈ Metric.closedBall x 1 ×ˢ ({v} : Set Pos),
      ‖fderiv ℝ (f t) z‖ ≤ C * Real.exp (-(c * ‖v‖)) := by
    intro z hz
    have hzv : z.2 = v := hz.2
    have h1 := norm_iteratedFDeriv_one (𝕜 := ℝ) (f := f t) (x := z)
    rw [← h1]
    have h := hf.density_derivatives t ht z 1 (by norm_num)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hf.C_pos.le)
    apply Real.exp_le_exp.mpr
    rw [hzv]
    nlinarith [norm_nonneg z.1, hf.c_pos]
  have hmem1 : (x, v) ∈ Metric.closedBall x 1 ×ˢ ({v} : Set Pos) :=
    ⟨Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hmem2 : (x - u, v) ∈ Metric.closedBall x 1 ×ˢ ({v} : Set Pos) := by
    refine ⟨?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa [norm_neg] using hu
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le (f := f t)
    (s := Metric.closedBall x 1 ×ˢ ({v} : Set Pos)) (C := C * Real.exp (-(c * ‖v‖)))
    hdiff hbound hS hmem1 hmem2
  have hnorm : ‖((x - u, v) : Phase) - (x, v)‖ = ‖u‖ := by
    have : ((x - u, v) : Phase) - (x, v) = (-u, 0) := by
      ext <;> simp
    rw [this, Prod.norm_def]
    simp [norm_neg]
  rw [hnorm] at key
  exact key

/-- Integrability of the phase slices of `f_t`, as functions of the velocity. -/
lemma lk_rb_slice_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y : Pos) :
    Integrable (fun v : Pos => f t (y, v)) (volume : Measure Pos) := by
  refine Integrable.mono' ((integrable_exp_neg_const_mul_norm hf.c_pos).const_mul C) ?_ ?_
  · exact ((dns_reference_slice_smooth hf.toDensData ht).continuous.comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v => ?_
    have := lk_rb_point_bound hf ht (y, v)
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, mul_comm] using this

/-- The Lipschitz constant of the spatial density, uniformly on the unit ball. -/
lemma lk_rb_rho_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x u : Pos) (hu : ‖u‖ ≤ 1) :
    ‖spatialDensity f t (x - u) - spatialDensity f t x‖ ≤
      (C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖u‖ := by
  unfold spatialDensity
  rw [← integral_sub (lk_rb_slice_integrable hf ht _) (lk_rb_slice_integrable hf ht _)]
  have hint : Integrable (fun v : Pos => (C * ‖u‖) * Real.exp (-(c * ‖v‖))) (volume : Measure Pos) :=
    (integrable_exp_neg_const_mul_norm hf.c_pos).const_mul _
  calc ‖∫ v : Pos, (f t (x - u, v) - f t (x, v))‖
      ≤ ∫ v : Pos, (C * ‖u‖) * Real.exp (-(c * ‖v‖)) := by
        refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun v => ?_)
        have := lk_rb_slice_lip hf ht x u v hu
        linarith [this, show (C * Real.exp (-(c * ‖v‖))) * ‖u‖ = (C * ‖u‖) * Real.exp (-(c * ‖v‖)) by ring]
    _ = (C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖u‖ := by
        rw [integral_const_mul]
        ring

/-- The spatial density is bounded. -/
lemma lk_rb_rho_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y : Pos) :
    ‖spatialDensity f t y‖ ≤ C * ∫ v : Pos, Real.exp (-(c * ‖v‖)) := by
  have h := dns_rho_bound' hf.toDensData ht y
  rwa [abs_of_nonneg hf.C_pos.le] at h

/-- The cutoff force is bounded by `8 ε^{-2}` uniformly. -/
lemma lk_rb_core_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖coreForce ζ ε x‖ ≤ 8 / ε ^ 2 := by
  refine (coreForce_le_softened ζ hζ hε x).trans ?_
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [norm_nonneg x])

/-- The bias kernel `D = K_ε - K` is odd. -/
lemma lk_rb_D_odd (ζ : ℝ → ℝ) (ε : ℝ) (u : Pos) :
    coreForce ζ ε (-u) - CoulombCutoff.coulombKernel 1 (-u) =
      -(coreForce ζ ε u - CoulombCutoff.coulombKernel 1 u) := by
  rw [xt_coreForce_neg]
  simp only [CoulombCutoff.coulombKernel, norm_neg, smul_neg]
  abel

/-- The bias kernel vanishes outside the ball of radius `ε`. -/
lemma lk_rb_D_far {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {u : Pos} (hu : ε ≤ ‖u‖) :
    coreForce ζ ε u - CoulombCutoff.coulombKernel 1 u = 0 := by
  rw [coreForce_eq_kernel hζ hε hu, sub_self]

/-- The bias kernel is bounded by `8 ε^{-2} + |u|^{-2}`, and integrable. -/
lemma lk_rb_D_integrable {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun u : Pos => coreForce ζ ε u - CoulombCutoff.coulombKernel 1 u) (volume : Measure Pos) := by
  have hg : Integrable ((Metric.ball (0 : Pos) ε).indicator
      (fun u : Pos => 8 / ε ^ 2 + ‖CoulombCutoff.coulombKernel 1 u‖)) (volume : Measure Pos) := by
    refine (integrable_indicator_iff measurableSet_ball).mpr ?_
    refine IntegrableOn.add (integrableOn_const (measure_ball_lt_top.ne)) ?_
    exact (CoulombCutoff.integrableOn_coulombKernel_ball 1 hε).norm
  refine Integrable.mono' hg ?_ ?_
  · exact ((xt_coreForce_meas hζ hε).sub coul_measurable).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => ?_
    by_cases hu : ‖u‖ < ε
    · have hmem : u ∈ Metric.ball (0 : Pos) ε := mem_ball_zero_iff.mpr hu
      rw [indicator_of_mem hmem]
      refine (norm_sub_le _ _).trans ?_
      have := lk_rb_core_bound hζ hε u
      linarith
    · push Not at hu
      have hmem : u ∉ Metric.ball (0 : Pos) ε := fun h => (not_lt.mpr hu) (mem_ball_zero_iff.mp h)
      rw [indicator_of_notMem hmem, lk_rb_D_far hζ hε hu, norm_zero]

/-- The mean field of the cutoff force in spatial form. -/
lemma lk_rb_forceMean_spatial {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    forceMean (coreForce ζ ε) f t x = ∫ y, spatialDensity f t y • coreForce ζ ε (x - y) := by
  have hK := xt_coreForce_meas hζ hε
  have hint : Integrable (fun z : Phase => f t z • coreForce ζ ε (x - z.1)) (volume : Measure Phase) := by
    refine Integrable.mono' ((dns_phase_probability_integrable hf.toDensData ht).norm.mul_const (8 / ε ^ 2)) ?_ ?_
    · exact ((dns_reference_slice_smooth hf.toDensData ht).continuous.aestronglyMeasurable).smul
        (hK.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun z => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (lk_rb_core_bound hζ hε _) (norm_nonneg _)
  unfold forceMean
  rw [dns_mark_integral_eq_vec hf.toDensData ht]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  congr 1
  funext y
  exact integral_smul_const (fun v => f t (y, v)) (coreForce ζ ε (x - y))

/-- The Coulomb field integrand is integrable. -/
lemma lk_rb_coul_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) :
    Integrable (fun y => spatialDensity f t y • CoulombCutoff.coulombKernel 1 (x - y)) (volume : Measure Pos) := by
  set M := C * ∫ v : Pos, Real.exp (-(c * ‖v‖)) with hM
  set g0 : Pos → ℝ := (Metric.ball (0 : Pos) 1).indicator (fun u => ‖CoulombCutoff.coulombKernel 1 u‖) with hg0
  have hg0i : Integrable g0 (volume : Measure Pos) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((CoulombCutoff.integrableOn_coulombKernel_ball 1 one_pos).norm)
  refine Integrable.mono' (((hg0i.comp_sub_left x).const_mul M).add (dns_spatial_integrable hf.toDensData ht).norm) ?_ ?_
  · have hmeas : Measurable (fun y : Pos => spatialDensity f t y • CoulombCutoff.coulombKernel 1 (x - y)) :=
      (dns_rho_measurable hf.toDensData ht).smul (coul_measurable.comp (measurable_const.sub measurable_id))
    exact hmeas.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul]
    have hρ := lk_rb_rho_bound hf ht y
    by_cases hy : ‖x - y‖ < 1
    · have hmem : x - y ∈ Metric.ball (0 : Pos) 1 := mem_ball_zero_iff.mpr (by simpa using hy)
      have hgy : g0 (x - y) = ‖CoulombCutoff.coulombKernel 1 (x - y)‖ := by
        rw [hg0, indicator_of_mem hmem]
      have hn : 0 ≤ ‖spatialDensity f t y‖ := norm_nonneg _
      have h1 : ‖spatialDensity f t y‖ * ‖CoulombCutoff.coulombKernel 1 (x - y)‖ ≤
          M * ‖CoulombCutoff.coulombKernel 1 (x - y)‖ :=
        mul_le_mul_of_nonneg_right (by rw [hM]; exact hρ) (norm_nonneg _)
      have h2 : (M * g0 (x - y) + ‖spatialDensity f t y‖) ≥ M * ‖CoulombCutoff.coulombKernel 1 (x - y)‖ := by
        rw [hgy]; linarith [norm_nonneg (spatialDensity f t y)]
      simp only [Pi.add_apply, Function.comp_apply]
      linarith
    · push Not at hy
      have hmem : x - y ∉ Metric.ball (0 : Pos) 1 := fun h => (not_lt.mpr hy) (mem_ball_zero_iff.mp h)
      have hgy : g0 (x - y) = 0 := by rw [hg0, indicator_of_notMem hmem]
      have hcoul : ‖CoulombCutoff.coulombKernel 1 (x - y)‖ ≤ 1 := by
        unfold CoulombCutoff.coulombKernel
        rw [norm_smul]
        have e : ‖(1:ℝ) * (‖x - y‖ ^ 3)⁻¹‖ = (‖x - y‖ ^ 3)⁻¹ := by
          rw [one_mul, norm_inv, norm_pow, norm_norm]
        rw [e]
        have h3 : (1:ℝ) ≤ ‖x - y‖ ^ 3 := one_le_pow₀ hy
        have hpos : (0:ℝ) < ‖x - y‖ ^ 3 := pow_pos (by linarith) 3
        have h2 : (1:ℝ) ≤ ‖x - y‖ ^ 2 := one_le_pow₀ hy
        rw [inv_mul_le_iff₀ hpos]
        nlinarith [norm_nonneg (x - y)]
      have hfar := mul_le_of_le_one_right (norm_nonneg (spatialDensity f t y)) hcoul
      simp only [Pi.add_apply, hgy, mul_zero, zero_add]
      exact hfar

/-- The bias kernel of the ζ-core is integrable against the density. -/
lemma lk_rb_core_integrable {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {T pad C c : ℝ}
    {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (x : Pos) :
    Integrable (fun y => spatialDensity f t y • coreForce ζ ε (x - y)) (volume : Measure Pos) := by
  refine Integrable.mono' ((dns_spatial_integrable hf.toDensData ht).norm.mul_const (8 / ε ^ 2)) ?_ ?_
  · exact ((dns_rho_measurable hf.toDensData ht).smul
      ((xt_coreForce_meas hζ hε).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (lk_rb_core_bound hζ hε _) (norm_nonneg _)

/-- The volume of a ball in `Pos`. -/
lemma lk_rb_ball_vol {ε : ℝ} (hε : 0 < ε) :
    (volume (Metric.ball (0 : Pos) ε)).toReal = ε ^ 3 * (volume (Metric.ball (0 : Pos) 1)).toReal := by
  rw [Measure.addHaar_ball_of_pos volume 0 hε, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp

/-- The cutoff bias on the mean field, in the form `B ε²` with an explicit `B`. -/
lemma lk_rb_bias {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (x : Pos) :
    ‖forceMean (coreForce ζ ε) f t x - E f t x‖ ≤
      (C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * (8 * (volume (Metric.ball (0 : Pos) 1)).toReal + 4 * Real.pi) * ε ^ 2 := by
  set L := C * ∫ v : Pos, Real.exp (-(c * ‖v‖)) with hLdef
  have hL0 : 0 ≤ L := mul_nonneg hf.C_pos.le (integral_nonneg fun v => (Real.exp_pos _).le)
  have hE : E f t x = ∫ y, spatialDensity f t y • CoulombCutoff.coulombKernel 1 (x - y) := rfl
  have hρint := dns_spatial_integrable hf.toDensData ht
  have hρm := dns_rho_measurable hf.toDensData ht
  have hDm : Measurable (fun r : Pos => coreForce ζ ε r - CoulombCutoff.coulombKernel 1 r) :=
    (xt_coreForce_meas hζ hε).sub coul_measurable
  rw [lk_rb_forceMean_spatial hf ht hζ hε x, hE, ← integral_sub (lk_rb_core_integrable hζ hε hf ht x)
    (lk_rb_coul_integrable hf ht x)]
  have hmain : ∫ y, (spatialDensity f t y • coreForce ζ ε (x - y) -
      spatialDensity f t y • CoulombCutoff.coulombKernel 1 (x - y)) =
      ∫ y, spatialDensity f t y • (coreForce ζ ε (x - y) - CoulombCutoff.coulombKernel 1 (x - y)) := by
    congr 1; funext y; rw [smul_sub]
  rw [hmain]
  set D : Pos → Pos := fun r => coreForce ζ ε r - CoulombCutoff.coulombKernel 1 r with hDdef
  have hDint : Integrable D (volume : Measure Pos) := lk_rb_D_integrable hζ hε
  have hDzero : ∫ r, D r = 0 := by
    have h1 := integral_neg_eq_self D (volume : Measure Pos)
    have hodd : ∀ r, D (-r) = -D r := fun r => lk_rb_D_odd ζ ε r
    simp only [hodd, integral_neg] at h1
    have h2 : (∫ r, D r) + (∫ r, D r) = 0 := by
      nth_rw 2 [← h1]
      exact add_neg_cancel _
    have h3 : (2:ℝ) • ∫ r, D r = 0 := by rw [two_smul]; exact h2
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have hsub := integral_sub_left_eq_self
    (fun y => spatialDensity f t y • D (x - y)) (volume : Measure Pos) x
  simp only [sub_sub_cancel] at hsub
  rw [← hsub]
  have hρxD : ∫ r, spatialDensity f t x • D r = 0 := by
    rw [integral_smul, hDzero, smul_zero]
  have hρxInt : Integrable (fun r => spatialDensity f t x • D r) (volume : Measure Pos) :=
    hDint.smul (spatialDensity f t x)
  have hdiff_fun : ∀ r : Pos, (spatialDensity f t (x - r) - spatialDensity f t x) • D r =
      spatialDensity f t (x - r) • D r - spatialDensity f t x • D r := fun r => sub_smul _ _ _
  have diff_bound : ∀ r : Pos,
      ‖(spatialDensity f t (x - r) - spatialDensity f t x) • D r‖ ≤
        (Metric.ball (0 : Pos) ε).indicator (fun r => (L * ε) * (8 / ε ^ 2 + ‖CoulombCutoff.coulombKernel 1 r‖)) r := by
    intro r
    rw [norm_smul]
    by_cases hr : ‖r‖ < ε
    · rw [Set.indicator_of_mem (mem_ball_zero_iff.2 hr)]
      have ha : ‖spatialDensity f t (x - r) - spatialDensity f t x‖ ≤ L * ε := by
        have h1 := lk_rb_rho_lip hf ht x r (by linarith)
        exact h1.trans (mul_le_mul_of_nonneg_left hr.le hL0)
      have hb : ‖D r‖ ≤ 8 / ε ^ 2 + ‖CoulombCutoff.coulombKernel 1 r‖ := by
        have := lk_rb_core_bound hζ hε r
        exact (norm_sub_le _ _).trans (by linarith)
      exact mul_le_mul ha hb (norm_nonneg _) (mul_nonneg hL0 hε.le)
    · rw [Set.indicator_of_notMem (fun h => hr (mem_ball_zero_iff.1 h))]
      have hz : D r = 0 := lk_rb_D_far hζ hε (not_lt.1 hr)
      rw [hz, norm_zero, mul_zero]
  have hgI : IntegrableOn (fun r : Pos => (L * ε) * (8 / ε ^ 2 + ‖CoulombCutoff.coulombKernel 1 r‖))
      (Metric.ball (0 : Pos) ε) (volume : Measure Pos) :=
    (((integrableOn_const measure_ball_lt_top.ne).add
      (CoulombCutoff.integrableOn_coulombKernel_ball 1 hε).norm)).const_mul (L * ε)
  have gb_int : Integrable ((Metric.ball (0 : Pos) ε).indicator
      (fun r : Pos => (L * ε) * (8 / ε ^ 2 + ‖CoulombCutoff.coulombKernel 1 r‖))) (volume : Measure Pos) :=
    IntegrableOn.integrable_indicator hgI measurableSet_ball
  have hdiff_int : Integrable (fun r => (spatialDensity f t (x - r) - spatialDensity f t x) • D r)
      (volume : Measure Pos) :=
    Integrable.mono' gb_int
      ((((hρm.comp (measurable_const.sub measurable_id)).sub measurable_const).smul hDm).aestronglyMeasurable)
      (Filter.Eventually.of_forall diff_bound)
  have hpart : ∫ r, spatialDensity f t (x - r) • D r =
      ∫ r, (spatialDensity f t (x - r) - spatialDensity f t x) • D r := by
    have e : (fun r => spatialDensity f t (x - r) • D r) =
        fun r => (spatialDensity f t (x - r) - spatialDensity f t x) • D r +
          spatialDensity f t x • D r := by
      funext r; rw [← add_smul, sub_add_cancel]
    rw [e, integral_add hdiff_int hρxInt, hρxD, add_zero]
  rw [hpart]
  calc ‖∫ r, (spatialDensity f t (x - r) - spatialDensity f t x) • D r‖
      ≤ ∫ r, (Metric.ball (0 : Pos) ε).indicator
          (fun r : Pos => (L * ε) * (8 / ε ^ 2 + ‖CoulombCutoff.coulombKernel 1 r‖)) r :=
        norm_integral_le_of_norm_le gb_int (Filter.Eventually.of_forall diff_bound)
    _ = L * (8 * (volume (Metric.ball (0 : Pos) 1)).toReal + 4 * Real.pi) * ε ^ 2 := by
        rw [integral_indicator measurableSet_ball, integral_const_mul,
          integral_add (integrableOn_const measure_ball_lt_top.ne)
            (CoulombCutoff.integrableOn_coulombKernel_ball 1 hε).norm,
          setIntegral_const, CoulombCutoff.integral_norm_coulombKernel_ball 1 hε, measureReal_def,
          lk_rb_ball_vol hε]
        simp only [abs_one, smul_eq_mul]
        field_simp
    _ = (C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * (8 * (volume (Metric.ball (0 : Pos) 1)).toReal + 4 * Real.pi) * ε ^ 2 := by rw [hLdef]

end ChaosF.Proofs
