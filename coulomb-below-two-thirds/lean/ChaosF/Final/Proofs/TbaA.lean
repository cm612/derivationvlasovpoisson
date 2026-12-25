module

public import ChaosF.Gen.KernelBasic

/-! # Part F, general data: `DensData` / `BaseData` versions of the Part D density lemmas (prefix `tba_`)

Copies of `RepulsiveChaos` lemmas whose hypothesis is `RepulsiveData` (which asks the score bound `field_score_derivatives`,
false for thermal data), restated for `DensData` (density clauses only) or `BaseData` (plus the bound of `E` and its
derivatives of order `1..3`, which `BaseData.field_derivatives` gives). Proofs are verbatim, except the replaced hypothesis:
* `tba_density_bounds`, `tba_field_lipschitz`: copies of `RepulsiveChaos.repulsive_density_bounds`, `repulsive_field_lipschitz`
  (`Infra/Product/P3.lean` L83-197); the score bound is replaced by `BaseData.field_derivatives`.
* `tba_spatial_*`, `tba_markLaw_facts`: copies of `Step/Exterior/Mean.lean` and `Likelihood/Identity.lean` `markLaw_facts`. -/

@[expose] public section

namespace ChaosF.Tba

open MeasureTheory Set CoulombCutoff RepulsiveChaos
open scoped ENNReal ContDiff

theorem tba_spatial_nonneg {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) :
    0 ≤ CoulombCutoff.spatialDensity f t x :=
  integral_nonneg fun v => (hf.positive t ht (x, v)).le

theorem tba_spatial_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) :
    CoulombCutoff.spatialDensity f t x ≤ rhoBound C c := by
  unfold CoulombCutoff.spatialDensity rhoBound
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => (hf.positive t ht (x, v)).le)
    ((expNorm_integrable hf.c_pos).const_mul C) (Filter.Eventually.of_forall fun v => ?_)
  have h := (gen_dens_bounds hf ht (x, v)).2
  dsimp only at h
  have hle : Real.exp (-c * (‖x‖ + ‖v‖)) ≤ Real.exp (-c * ‖v‖) := by
    apply Real.exp_le_exp.mpr
    nlinarith [norm_nonneg x, hf.c_pos]
  exact h.trans (mul_le_mul_of_nonneg_left hle hf.C_pos.le)

theorem tba_spatial_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) :
    Integrable (CoulombCutoff.spatialDensity f t) := by
  have hint : Integrable (f t) (volume.prod volume : Measure (Pos × Pos)) := by
    rw [← Measure.volume_eq_prod]; exact (hf.probability t ht).1
  exact hint.integral_prod_left

theorem tba_spatial_measurable {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) :
    Measurable (CoulombCutoff.spatialDensity f t) := by
  have hc : Continuous (fun p : Pos × Pos => f t p) := (gen_dens_contDiff hf ht).continuous
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))).measurable

/-- `markLaw_facts` for density data (the product law is the product measure by definition). -/
theorem tba_markLaw_facts {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) :
    ∀ t ∈ paddedWindow T pad, IsProbabilityMeasure (markLaw f t) ∧
      (∀ N : ℕ, productLaw f t N = Measure.pi (fun _ : Fin N => markLaw f t)) :=
  fun t ht => ⟨gen_markLaw_prob hf ht, fun N => rfl⟩

/-- Spatial slice integrability and its uniform upper bound, using only the assumed
joint density regularity. -/
theorem tba_density_bounds {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ContDiff ℝ 4 (f t) ∧
    (∀ z, 0 ≤ f t z ∧ f t z ≤ C*Real.exp (-(c*‖z.2‖))) ∧
    (∀ x, Integrable (fun v : Pos => f t (x,v))) ∧
    (∀ x, 0 ≤ spatialDensity f t x ∧
      spatialDensity f t x ≤ C*∫ v : Pos, Real.exp (-(c*‖v‖))) := by
  have hc : ContDiff ℝ 4 (f t) := by
    rw [← contDiffOn_univ]
    apply hf.smooth4.comp (t := paddedWindow T pad ×ˢ (univ : Set Phase))
      (contDiff_const.prodMk contDiff_id).contDiffOn
    intro z hz
    exact ⟨ht,Set.mem_univ _⟩
  have hdec : ∀ z, 0 ≤ f t z ∧ f t z ≤ C*Real.exp (-(c*‖z.2‖)) := by
    intro z
    have h := hf.density_derivatives t ht z 0 (by omega)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z)] at h
    refine ⟨(hf.positive t ht z).le,h.trans ?_⟩
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hf.C_pos.le
    have hs := mul_nonneg hf.c_pos.le (norm_nonneg z.1)
    linarith
  have hint : ∀ x, Integrable (fun v : Pos => f t (x,v)) := by
    intro x
    refine Integrable.mono' ((integrable_exp_neg_const_mul_norm hf.c_pos).const_mul C)
      (hc.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hf.positive t ht (x,v))]
    exact (hdec (x,v)).2
  refine ⟨hc,hdec,hint,?_⟩
  intro x
  refine ⟨integral_nonneg (fun v => (hdec (x,v)).1),?_⟩
  unfold spatialDensity
  rw [← integral_const_mul]
  exact integral_mono (hint x) ((integrable_exp_neg_const_mul_norm hf.c_pos).const_mul C)
    (fun v => (hdec (x,v)).2)

/-- Reference field is differentiable from the density, so the printed
fderiv bound in the data can legitimately be turned into a Lipschitz bound. -/
theorem tba_field_lipschitz {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ∀ x y, ‖E f t x-E f t y‖ ≤ C*‖x-y‖ := by
  obtain ⟨hc,hdec,hint,hρ⟩ := tba_density_bounds hf.toDensData ht
  let I := ∫ v : Pos, Real.exp (-(c*‖v‖))
  have hI : 0 ≤ I := integral_nonneg (fun v => (Real.exp_pos _).le)
  have hC0 : 0 ≤ C := hf.C_pos.le
  have hnorm : ∀ v x y : Pos, |f t (x,v)-f t (y,v)| ≤
      C*Real.exp (-(c*‖v‖))*‖x-y‖ := by
    intro v x y
    let S := {z : Phase | z.2 = v}
    have hS : Convex ℝ S := by
      intro p hp q hq a b ha hb hab
      change p.2 = v at hp
      change q.2 = v at hq
      change a • p.2 + b • q.2 = v
      rw [hp,hq,← add_smul,hab,one_smul]
    have hder : ∀ z ∈ S, ‖fderiv ℝ (f t) z‖ ≤ C*Real.exp (-(c*‖v‖)) := by
      intro z hz
      have h := hf.density_derivatives t ht z 1 (by omega)
      rw [norm_iteratedFDeriv_one] at h
      apply h.trans
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hf.C_pos.le
      change z.2 = v at hz
      rw [hz]
      nlinarith [mul_nonneg hf.c_pos.le (norm_nonneg z.1)]
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hc.differentiable (by norm_num) z) hder hS
      (show (y,v) ∈ S from rfl) (show (x,v) ∈ S from rfl)
    simpa [Real.norm_eq_abs,Prod.norm_def] using h
  have hρlip : ∀ x y, |spatialDensity f t x-spatialDensity f t y| ≤ C*I*‖x-y‖ := by
    intro x y
    unfold spatialDensity
    rw [← integral_sub (hint x) (hint y),← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le
      ((integrable_exp_neg_const_mul_norm hf.c_pos).const_mul (C*‖x-y‖))
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs]; linarith [hnorm v x y])
    rw [integral_const_mul] at h
    change _ ≤ C*(∫ v : Pos, Real.exp (-(c*‖v‖)))*‖x-y‖
    linarith
  have hρi : Integrable (spatialDensity f t) := (hf.probability t ht).1.integral_prod_left
  have hρH : ∀ x y, |spatialDensity f t x-spatialDensity f t y| ≤
      2*C*I*‖x-y‖^(1/2 : ℝ) := by
    intro x y
    by_cases hz : x = y
    · simp [hz]
    have hpos : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    by_cases hxy : ‖x-y‖ ≤ 1
    · have h := Real.rpow_le_rpow_of_exponent_ge hpos hxy (show (1/2 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h
      refine (hρlip x y).trans ?_
      have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ C*I by positivity)
      nlinarith [mul_nonneg (show 0 ≤ C*I by positivity) (Real.rpow_nonneg (norm_nonneg (x-y)) (1/2 : ℝ))]
    · have h := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) (show 0 ≤ (1/2 : ℝ) by norm_num)
      have hxy' : |spatialDensity f t x-spatialDensity f t y| ≤ 2*C*I := by
        have h1 := hρ x; have h2 := hρ y
        have hx := h1.2; have hy := h2.2
        change _ ≤ C*I at hx hy
        exact abs_le.mpr ⟨by linarith [h1.1,h2.1],by linarith [h1.1,h2.1]⟩
      exact hxy'.trans (by nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*C*I by exact mul_nonneg (by positivity) hI)])
  obtain ⟨K,_,hK⟩ := kernelConv_C1_holder (α := (1/2 : ℝ)) (by norm_num) (by norm_num)
  have hE : ContDiff ℝ 1 (E f t) := by
    change ContDiff ℝ 1 (selfField 1 f t)
    rw [selfField_eq_kernelConv]
    apply (hK 1 (spatialDensity f t) (C*I) (2*C*I) hρi (fun x => ?_) hρH).1
    rw [abs_of_nonneg (hρ x).1]
    exact (hρ x).2
  intro x y
  apply Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hE.differentiable (by norm_num) z)
    (fun z _ => ?_) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  have h := hf.field_derivatives t ht (z,0) 1 (by omega)
  rw [norm_iteratedFDeriv_one] at h
  exact h
theorem tba_integrable_rho_coul {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y : Pos) :
    Integrable (fun x : Pos => CoulombCutoff.spatialDensity f t x •
      CoulombCutoff.coulombKernel 1 (y - x)) := by
  have hmeas : Measurable (fun x : Pos => CoulombCutoff.spatialDensity f t x •
      CoulombCutoff.coulombKernel 1 (y - x)) :=
    (tba_spatial_measurable hf ht).smul (by unfold CoulombCutoff.coulombKernel; fun_prop)
  have hbd : Integrable (fun x : Pos => rhoBound Cd cd * (if ‖y - x‖ ≤ 1 then (‖y - x‖ ^ 2)⁻¹ else 0)
      + CoulombCutoff.spatialDensity f t x) := by
    refine Integrable.add ?_ (tba_spatial_integrable hf ht)
    refine Integrable.const_mul ?_ _
    have := (integrable_inv_sq_ball 1).comp_sub_left y
    exact this
  refine Integrable.mono' hbd hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (tba_spatial_nonneg hf ht x), norm_coulomb]
  have hρ := tba_spatial_le hf ht x
  have hρ0 := tba_spatial_nonneg hf ht x
  have hK : 0 ≤ (‖y - x‖ ^ 2)⁻¹ := by positivity
  by_cases h1 : ‖y - x‖ ≤ 1
  · simp only [h1, ite_true]
    nlinarith [mul_le_mul_of_nonneg_right hρ hK]
  · simp only [h1, ite_false, mul_zero, zero_add]
    have hn : 1 ≤ ‖y - x‖ := le_of_lt (not_le.mp h1)
    have : (‖y - x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left this hρ0]

theorem tba_phaseLaw_integral {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Phase → E) :
    ∫ w, g w ∂(phaseLaw f t) = ∫ w, f t w • g w := by
  unfold phaseLaw
  have hm : Measurable (fun z => ENNReal.ofReal (f t z)) :=
    ENNReal.measurable_ofReal.comp ((gen_dens_contDiff hf ht).continuous).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (hf.positive t ht z).le]

/-- Mean over one row: `∫ g(y - w.1) dμ(w) = ∫ ρ(x) g(y - x) dx` for bounded measurable `g`. -/
theorem tba_phaseLaw_mean {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
    (y : Pos) {g : Pos → E} (hgm : Measurable g) {B : ℝ} (hgB : ∀ z, ‖g z‖ ≤ B) :
    ∫ w : Phase, g (y - w.1) ∂(phaseLaw f t) =
      ∫ x : Pos, CoulombCutoff.spatialDensity f t x • g (y - x) := by
  rw [tba_phaseLaw_integral hf ht]
  have hfi : Integrable (f t) (volume : Measure Phase) := (hf.probability t ht).1
  have hmeas : Measurable (fun w : Phase => f t w • g (y - w.1)) :=
    ((gen_dens_contDiff hf ht).continuous).measurable.smul (hgm.comp (measurable_const.sub measurable_fst))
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

/-- `xt_marg` for density data (Section2 `xt_marg` takes `ChaosData`). -/
theorem tba_xt_marg {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad Cf cf f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Pos) {g : Pos → ℝ} (hgm : Measurable g) {B : ℝ}
    (hgB : ∀ v, ‖g v‖ ≤ B) :
    ∫ w : Phase, g (z - w.1) ∂(RepulsiveChaos.markLaw f t) =
      ∫ x : Pos, CoulombCutoff.spatialDensity f t x * g (z - x) := by
  show ∫ w : Phase, g (z - w.1) ∂(RepulsiveChaos.phaseLaw f t) = _
  have h := tba_phaseLaw_mean hf ht z hgm hgB
  simpa only [smul_eq_mul] using h

end ChaosF.Tba
