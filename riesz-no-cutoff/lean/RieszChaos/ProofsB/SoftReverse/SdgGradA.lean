module

public import RieszChaos.ProofsB.SoftReverse.SdxL2b
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Time Minkowski in squared form and measurability of parametric derivatives (prefix `sdg_`) -/

set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- Cauchy–Schwarz in time: `(∫_s^t g)² ≤ (t-s) ∫_s^t g²` for bounded measurable `g`. -/
lemma sdg_cs_time {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ u, |g u| ≤ M) {s t : ℝ}
    (hst : s ≤ t) :
    (∫ u in Ioc s t, g u) ^ 2 ≤ (t - s) * ∫ u in Ioc s t, g u ^ 2 := by
  have hi1 : Integrable g (volume.restrict (Ioc s t)) :=
    Integrable.of_bound hg.aestronglyMeasurable M
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hM u)
  have hi2 : Integrable (fun u => g u ^ 2) (volume.restrict (Ioc s t)) :=
    Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM u) 2)
  have hm : ∫ _ in Ioc s t, (1 : ℝ) = t - s := by simp [hst]
  have key := sdg_disc (t - s) (∫ u in Ioc s t, g u) (∫ u in Ioc s t, g u ^ 2) (fun x => ?_)
  · exact key
  have e : ∫ u in Ioc s t, (g u - x) ^ 2
      = (∫ u in Ioc s t, g u ^ 2) - 2 * x * (∫ u in Ioc s t, g u) + x ^ 2 * (t - s) := by
    have h1 : ∀ u, (g u - x) ^ 2 = (g u ^ 2 - 2 * x * g u) + x ^ 2 * 1 := fun u => by ring
    simp_rw [h1]
    have i1 : Integrable (fun u => g u ^ 2 - 2 * x * g u) (volume.restrict (Ioc s t)) :=
      hi2.sub (hi1.const_mul _)
    rw [integral_add i1 (integrable_const _), integral_sub hi2 (hi1.const_mul _),
      integral_const_mul (2 * x), integral_const_mul (x ^ 2), hm]
  rw [← e]
  exact integral_nonneg fun u => sq_nonneg _

/-- Triple exchange `∫z∫z'∫u = ∫u∫z∫z'` for bounded measurable functions. -/
lemma sdg_swap3 {G : ℝ × Phase × Phase → ℝ} (hG : Measurable G) {M : ℝ} (hM : ∀ q, |G q| ≤ M)
    (s t : ℝ) :
    ∫ z, ∫ z', (∫ u in Ioc s t, G (u, z, z')) ∂μ ∂μ
      = ∫ u in Ioc s t, ∫ z, ∫ z', G (u, z, z') ∂μ ∂μ := by
  have e1 : ∀ z : Phase, ∫ z', (∫ u in Ioc s t, G (u, z, z')) ∂μ
      = ∫ u in Ioc s t, ∫ z', G (u, z, z') ∂μ := by
    intro z
    refine integral_integral_swap (f := fun z' u => G (u, z, z')) ?_
    refine Integrable.of_bound (C := M) ?_ (ae_of_all _ fun p => ?_)
    · exact (hG.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hM _
  simp_rw [e1]
  refine integral_integral_swap (f := fun z u => ∫ z', G (u, z, z') ∂μ) ?_
  have hm : Measurable (fun p : Phase × ℝ => ∫ z', G (p.2, p.1, z') ∂μ) :=
    sdx_meas_int (f := fun (p : Phase × ℝ) (z' : Phase) => G (p.2, p.1, z'))
      (hG.comp ((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  refine Integrable.of_bound (C := M) hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  exact sdg_int_const_bound fun w => hM _

/-- Minkowski in time, squared form. -/
lemma sdg_tm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : ℝ × Phase × Phase → E} (hVm : StronglyMeasurable V) {M : ℝ} (hVB : ∀ q, ‖V q‖ ≤ M)
    {s t : ℝ} (hst : s ≤ t) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ u ∈ Ioc s t, ∫ z, ∫ z', ‖V (u, z, z')‖ ^ 2 ∂μ ∂μ ≤ φ u) :
    ∫ z, ∫ z', ‖∫ u in Ioc s t, V (u, z, z')‖ ^ 2 ∂μ ∂μ ≤ (t - s) * ∫ u in Ioc s t, φ u := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hVB (0, 0, 0))
  set G : ℝ × Phase × Phase → ℝ := fun q => ‖V q‖ ^ 2 with hGdef
  have hG : Measurable G := hVm.norm.measurable.pow_const 2
  have hGb : ∀ q, |G q| ≤ M ^ 2 := fun q => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hVB q) 2
  have hpt : ∀ z z' : Phase, ‖∫ u in Ioc s t, V (u, z, z')‖ ^ 2
      ≤ (t - s) * ∫ u in Ioc s t, G (u, z, z') := by
    intro z z'
    have hm : Measurable (fun u : ℝ => ‖V (u, z, z')‖) :=
      hVm.norm.measurable.comp (measurable_id.prodMk measurable_const)
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 2) ?_
    exact sdg_cs_time hm (M := M) (fun u => by rw [abs_of_nonneg (norm_nonneg _)]; exact hVB _) hst
  have m1 : Measurable (fun p : Phase × Phase => (t - s) * ∫ u in Ioc s t, G (u, p.1, p.2)) := by
    refine Measurable.const_mul ?_ _
    have : Measurable (fun q : (Phase × Phase) × ℝ => G (q.2, q.1.1, q.1.2)) :=
      hG.comp (measurable_snd.prodMk ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_fst)))
    exact (this.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc s t))).measurable
  have b1 : ∀ z z' : Phase, |(t - s) * ∫ u in Ioc s t, G (u, z, z')| ≤ (t - s) * (M ^ 2 * (t - s)) := by
    intro z z'
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hst)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hst)
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc s t)
      (f := fun u => G (u, z, z')) (C := M ^ 2) measure_Ioc_lt_top
      (fun u _ => by rw [Real.norm_eq_abs]; exact hGb _)
    rwa [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hst] at this
  have i1 : ∀ z : Phase, Integrable (fun z' => (t - s) * ∫ u in Ioc s t, G (u, z, z')) μ := fun z =>
    sdx_bdd_int (m1.comp (measurable_const.prodMk measurable_id)) (b1 z)
  have i2 : Integrable (fun z => ∫ z', ((t - s) * ∫ u in Ioc s t, G (u, z, z')) ∂μ) μ :=
    sdx_bdd_int (sdx_meas_int (f := fun z z' : Phase => (t - s) * ∫ u in Ioc s t, G (u, z, z')) m1)
      (D := (t - s) * (M ^ 2 * (t - s))) (fun z => sdg_int_const_bound (b1 z))
  have step1 : ∫ z, ∫ z', ‖∫ u in Ioc s t, V (u, z, z')‖ ^ 2 ∂μ ∂μ
      ≤ ∫ z, ∫ z', ((t - s) * ∫ u in Ioc s t, G (u, z, z')) ∂μ ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun z' => sq_nonneg _) i2
      (ae_of_all _ fun z => integral_mono_of_nonneg (ae_of_all _ fun z' => sq_nonneg _) (i1 z)
        (ae_of_all _ fun z' => hpt z z'))
  refine step1.trans ?_
  have e : ∫ z, ∫ z', ((t - s) * ∫ u in Ioc s t, G (u, z, z')) ∂μ ∂μ
      = (t - s) * ∫ u in Ioc s t, ∫ z, ∫ z', G (u, z, z') ∂μ ∂μ := by
    simp only [integral_const_mul]
    rw [sdg_swap3 hG hGb]
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hst)
  refine integral_mono_of_nonneg
    (ae_of_all _ fun u => integral_nonneg fun z => integral_nonneg fun z' => sq_nonneg _)
    (hφ.integrableOn_Ioc) ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun u hu => h u hu)

/-- Joint measurability of the first mark derivative of a time-dependent kernel. -/
lemma sdg_D1_meas {F : ℝ → Phase → Phase → ℝ}
    (hFc : Continuous (fun p : ℝ × Phase × Phase => F p.1 p.2.1 p.2.2))
    (hFd : ∀ u, ContDiff ℝ 1 (fun p : Phase × Phase => F u p.1 p.2)) :
    StronglyMeasurable (fun q : ℝ × Phase × Phase => sdx_D1 (F q.1) q.2.1 q.2.2) := by
  have hf : Continuous (Function.uncurry (fun (x : ℝ × Phase) (a : Phase) => F x.1 a x.2)) :=
    hFc.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  have h := measurable_fderiv_with_param (𝕜 := ℝ) hf
  have h2 := h.comp (f := fun q : ℝ × Phase × Phase => ((q.1, q.2.2), q.2.1))
    ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd))
  have e : (fun q : ℝ × Phase × Phase => sdx_D1 (F q.1) q.2.1 q.2.2)
      = fun q => fderiv ℝ (fun a => F q.1 a q.2.2) q.2.1 :=
    funext fun q => (sdx_D1_has (hFd q.1) q.2.1 q.2.2).fderiv.symm
  rw [e]
  exact h2.stronglyMeasurable

/-- Joint measurability of the second mark derivative of a time-dependent kernel. -/
lemma sdg_D2_meas {F : ℝ → Phase → Phase → ℝ}
    (hFc : Continuous (fun p : ℝ × Phase × Phase => F p.1 p.2.1 p.2.2))
    (hFd : ∀ u, ContDiff ℝ 1 (fun p : Phase × Phase => F u p.1 p.2)) :
    StronglyMeasurable (fun q : ℝ × Phase × Phase => sdx_D2 (F q.1) q.2.1 q.2.2) := by
  have hf : Continuous (Function.uncurry (fun (x : ℝ × Phase) (a : Phase) => F x.1 x.2 a)) :=
    hFc.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have h := measurable_fderiv_with_param (𝕜 := ℝ) hf
  have h2 := h.comp (f := fun q : ℝ × Phase × Phase => ((q.1, q.2.1), q.2.2))
    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have e : (fun q : ℝ × Phase × Phase => sdx_D2 (F q.1) q.2.1 q.2.2)
      = fun q => fderiv ℝ (fun a => F q.1 q.2.1 a) q.2.2 :=
    funext fun q => (sdx_D2_has (hFd q.1) q.2.1 q.2.2).fderiv.symm
  rw [e]
  exact h2.stronglyMeasurable

end RieszChaos.ProofsB
