module

public import RieszChaos.ProofsB.ZeroSub.ZsbSlice

/-! # Regularised single-row kernels with separately specified transport

Adapted from the positive centring and regularised kernel proofs using
only the slice and frame properties. Constants here are for a fixed row.
-/
@[expose] public section

open MeasureTheory Set Filter Topology RieszChaos.Proofs
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

theorem zsb_pr_decay_fderiv {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (f t) z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay_two 1 (by norm_num) 9
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := by
    unfold japaneseBracket phaseNormSq
    have h2 : (0 : ℝ) ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by positivity
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := Real.sqrt_le_sqrt (by linarith)
  have hb : 0 < japaneseBracket z := by linarith
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_one] at hk
  have hD : 0 ≤ ‖fderiv ℝ (f t) z‖ := norm_nonneg _
  rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 8, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hb 8)]
  have hmono : ‖fderiv ℝ (f t) z‖ * japaneseBracket z ^ 8 ≤
      ‖fderiv ℝ (f t) z‖ * japaneseBracket z ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]

theorem zsb_pr_decay_value {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖f t z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := h.rapid_decay_two 0 (by norm_num) 9
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hb1 : 1 ≤ japaneseBracket z := by
    unfold japaneseBracket phaseNormSq
    have h2 : (0 : ℝ) ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by positivity
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := Real.sqrt_le_sqrt (by linarith)
  have hb : 0 < japaneseBracket z := by linarith
  have hk := hC t ht z
  rw [norm_iteratedFDeriv_zero] at hk
  have hD : 0 ≤ ‖f t z‖ := norm_nonneg _
  rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hb 8, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hb 8)]
  have hmono : ‖f t z‖ * japaneseBracket z ^ 8 ≤ ‖f t z‖ * japaneseBracket z ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by norm_num)) hD
  nlinarith [hmono, hk]

theorem zsb_pr_density_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
  ((h.contDiff_two t ht).continuous.measurable).ennreal_ofReal

theorem zsb_pr_vlasov_integral {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (zsb_pr_density_measurable h ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (h.positive t ht z).le]

theorem zsb_pr_vlasov_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Phase → E) :
    Integrable g (vlasovMeasure f t) ↔ Integrable (fun z => f t z • g z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' (zsb_pr_density_measurable h ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e : (fun z => (ENNReal.ofReal (f t z)).toReal • g z) = fun z => f t z • g z :=
    funext fun z => by rw [ENNReal.toReal_ofReal (h.positive t ht z).le]
  rw [e]

theorem zsb_pr_spatialDensity_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (y : Pos) :
    0 ≤ spatialDensity f t y :=
  integral_nonneg fun v => (h.positive t ht (y, v)).le

theorem zsb_pr_spatialDensity_integral {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫ y : Pos, spatialDensity f t y = 1 := by
  have hI := h.integrable t ht
  have hint : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hI
  rw [← h.mass t ht]
  unfold spatialDensity
  rw [Measure.volume_eq_prod, integral_prod _ hint]

theorem zsb_pr_bounded_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    Integrable (fun z : Phase => f t z • G (x - z.1)) (volume : Measure Phase) := by
  refine Integrable.mono' ((h.integrable t ht).norm.const_mul M) ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · exact ((h.contDiff_two t ht).continuous.measurable.smul
      (hGm.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hGb _) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem zsb_pr_fubini_bounded {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    ∫ z : Phase, f t z • G (x - z.1) = ∫ y : Pos, spatialDensity f t y • G (x - y) := by
  have hF := zsb_pr_bounded_integrable h ht hGm hGb x
  have hF' : Integrable (fun z : Phase => f t z • G (x - z.1))
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hF
  rw [Measure.volume_eq_prod, integral_prod _ hF']
  congr 1
  funext y
  simp only [spatialDensity]
  exact integral_smul_const _ _

theorem zsb_pr_kernel_field_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G) :
    Measurable (fun x : Pos => ∫ y : Pos, spatialDensity f t y • G (x - y)) := by
  have hρ : StronglyMeasurable (fun y : Pos => spatialDensity f t y) :=
    (((h.contDiff_two t ht).continuous.stronglyMeasurable :
      StronglyMeasurable (f t)) : StronglyMeasurable (fun z : Pos × Pos => f t z)).integral_prod_right'
  have hF : StronglyMeasurable (fun p : Pos × Pos => spatialDensity f t p.2 • G (p.1 - p.2)) :=
    (hρ.comp_measurable measurable_snd).smul
      (hGm.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact (hF.integral_prod_right').measurable

theorem zsb_pr_spatialDensity_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (spatialDensity f t) (volume : Measure Pos) := by
  have hint : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact h.integrable t ht
  have hF := ((integrable_prod_iff hint.aestronglyMeasurable).1 hint).2
  refine hF.congr (Filter.Eventually.of_forall fun y => ?_)
  show ∫ v : Pos, ‖f t (y, v)‖ = spatialDensity f t y
  exact integral_congr_ae (Filter.Eventually.of_forall fun v =>
    Real.norm_of_nonneg (h.positive t ht (y, v)).le)

theorem zsb_pr_kernel_field_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    ‖∫ y : Pos, spatialDensity f t y • G (x - y)‖ ≤ M := by
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    zsb_pr_spatialDensity_integrable h ht
  calc ‖∫ y : Pos, spatialDensity f t y • G (x - y)‖
      ≤ ∫ y : Pos, M * spatialDensity f t y :=
        norm_integral_le_of_norm_le (hρI.const_mul M)
          (Filter.Eventually.of_forall fun y => by
            rw [norm_smul, Real.norm_of_nonneg (zsb_pr_spatialDensity_nonneg h ht y)]
            exact (mul_le_mul_of_nonneg_left (hGb _)
              (zsb_pr_spatialDensity_nonneg h ht y)).trans_eq (mul_comm _ _))
    _ = M := by rw [integral_const_mul, zsb_pr_spatialDensity_integral h ht, mul_one]

theorem zsb_pr_mean_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    Integrable (fun z' : Phase => G (x - z'.1) - ∫ y : Pos, spatialDensity f t y • G (x - y))
      (vlasovMeasure f t) := by
  rw [zsb_pr_vlasov_integrable h ht]
  have e : (fun z' : Phase => f t z' • (G (x - z'.1) - ∫ y : Pos, spatialDensity f t y • G (x - y))) =
      fun z' => f t z' • G (x - z'.1) - f t z' • ∫ y : Pos, spatialDensity f t y • G (x - y) := by
    funext z'; rw [smul_sub]
  rw [e]
  exact (zsb_pr_bounded_integrable h ht hGm hGb x).sub ((h.integrable t ht).smul_const _)

theorem zsb_pr_mean_second_bounded {α T : ℝ} {f : ℝ → Phase → ℝ} (h : ZsbSlice α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    ∫ z' : Phase, (G (x - z'.1) - ∫ y : Pos, spatialDensity f t y • G (x - y))
      ∂(vlasovMeasure f t) = 0 := by
  rw [zsb_pr_vlasov_integral h ht]
  simp_rw [smul_sub]
  rw [integral_sub (zsb_pr_bounded_integrable h ht hGm hGb x)
    ((h.integrable t ht).smul_const _),
    zsb_pr_fubini_bounded h ht hGm hGb x, integral_smul_const, h.mass t ht, one_smul, sub_self]

#print axioms zsb_pr_decay_fderiv
#print axioms zsb_pr_decay_value
#print axioms zsb_pr_density_measurable
#print axioms zsb_pr_vlasov_integral
#print axioms zsb_pr_vlasov_integrable
#print axioms zsb_pr_spatialDensity_nonneg
#print axioms zsb_pr_spatialDensity_integral
#print axioms zsb_pr_bounded_integrable
#print axioms zsb_pr_fubini_bounded
#print axioms zsb_pr_kernel_field_measurable
#print axioms zsb_pr_spatialDensity_integrable
#print axioms zsb_pr_kernel_field_bound
#print axioms zsb_pr_mean_integrable
#print axioms zsb_pr_mean_second_bounded

end RieszChaos.ProofsB
