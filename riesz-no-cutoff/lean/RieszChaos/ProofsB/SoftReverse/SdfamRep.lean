module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.SoftReverse.SdfPert
public import RieszChaos.ProofsB.SchattenDuhamel

/-! # Helpers for the family theorem (prefix `sdfam_`)

* `sdfam_rep_sub`: the integral operator of a difference of bounded measurable kernels is the difference
  of the operators (a.e. representation, `μ` a probability measure).
* `sdfam_s4_add`: the Schatten-4 triangle inequality for two `S_4` operators.
* `sdfam_E_bounds`, `sdfam_delta_bound`: envelope bounds `sdyE a d ≤ d^{-a}` and the bound
  `d E₃ + √d E₂ + √d ≤ 3 d^{-3}` (for `0 < d ≤ 1`). -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

lemma sdfam_integrable_kernel {μ : Measure Phase} [IsProbabilityMeasure μ] {K : Phase → Phase → ℝ}
    (hK : Measurable (Function.uncurry K)) {B : ℝ} (hB : ∀ z z', |K z z'| ≤ B)
    (g : Lp ℝ 2 μ) (x : Phase) : Integrable (fun y => K x y * (g : Phase → ℝ) y) μ := by
  have hg : Integrable (g : Phase → ℝ) μ := (Lp.memLp g).integrable (by norm_num)
  have hm : Measurable (fun y => K x y) := hK.comp (measurable_const.prodMk measurable_id)
  refine Integrable.bdd_mul (c := B) hg hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs]
  exact hB x y

/-- The integral operator of the difference of two bounded measurable kernels is the difference of
the operators. -/
lemma sdfam_rep_sub {μ : Measure Phase} [IsProbabilityMeasure μ] {K1 K2 : Phase → Phase → ℝ}
    {T1 T2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {B1 B2 : ℝ}
    (hm1 : Measurable (Function.uncurry K1)) (hm2 : Measurable (Function.uncurry K2))
    (hb1 : ∀ z z', |K1 z z'| ≤ B1) (hb2 : ∀ z z', |K2 z z'| ≤ B2)
    (h1 : RepresentsIntegralOperator K1 T1) (h2 : RepresentsIntegralOperator K2 T2) :
    RepresentsIntegralOperator (fun z z' => K1 z z' - K2 z z') (T1 - T2) := by
  intro g
  filter_upwards [h1 g, h2 g, Lp.coeFn_sub (T1 g) (T2 g)] with x hx1 hx2 hx3
  have e : (T1 - T2) g = T1 g - T2 g := rfl
  rw [e, hx3, Pi.sub_apply, hx1, hx2]
  rw [← integral_sub (sdfam_integrable_kernel hm1 hb1 g x) (sdfam_integrable_kernel hm2 hb2 g x)]
  congr 1
  funext y
  simp only [sub_mul]

/-- Schatten-4 triangle inequality for two `S_4` operators. -/
lemma sdfam_s4_add {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P Q : E →L[ℝ] E} (hP : IsSchatten4 P) (hQ : IsSchatten4 Q) :
    ∃ h : IsSchatten4 (P + Q), schatten4Norm (P + Q) h ≤ schatten4Norm P hP + schatten4Norm Q hQ := by
  have hf : ∀ i : Fin 2, IsSchatten4 (![P, Q] i) := by
    intro i
    fin_cases i
    · exact hP
    · exact hQ
  have hs := sd_schatten4_finset_sum (Finset.univ : Finset (Fin 2)) ![P, Q] hf
  have hsum : (∑ i : Fin 2, ![P, Q] i) = P + Q := by
    simp [Fin.sum_univ_two]
  have h1 : IsSchatten4 (P + Q) := by
    rw [← hsum]
    exact hs.1
  refine ⟨h1, ?_⟩
  rw [sd_schatten4Norm_congr_op hsum.symm h1 hs.1]
  have hb := hs.2 hs.1
  simpa [Fin.sum_univ_two] using hb

lemma sdfam_E_bounds {d : ℝ} (hd0 : 0 < d) (x : Pos) :
    0 ≤ sdyE 2 d x ∧ sdyE 2 d x ≤ (d ^ 2)⁻¹ ∧ 0 ≤ sdyE 3 d x ∧ sdyE 3 d x ≤ (d ^ 3)⁻¹ := by
  have e2 : d ^ (-(2 : ℝ)) = (d ^ 2)⁻¹ := by
    rw [Real.rpow_neg hd0.le, Real.rpow_two]
  have e3 : d ^ (-(3 : ℝ)) = (d ^ 3)⁻¹ := by
    rw [Real.rpow_neg hd0.le]
    congr 1
    exact_mod_cast Real.rpow_natCast d 3
  refine ⟨sdfE_nonneg 2 d x, ?_, sdfE_nonneg 3 d x, ?_⟩
  · rw [← e2]; exact sdfE_le 2 d (by norm_num) hd0 x
  · rw [← e3]; exact sdfE_le 3 d (by norm_num) hd0 x

lemma sdfam_delta_bound {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) (E2 E3 : ℝ)
    (h2 : 0 ≤ E2) (h2b : E2 ≤ (d ^ 2)⁻¹) (h3 : 0 ≤ E3) (h3b : E3 ≤ (d ^ 3)⁻¹) :
    d * E3 + Real.sqrt d * E2 + Real.sqrt d ≤ 3 * (d ^ 3)⁻¹ := by
  have hs1 : Real.sqrt d ≤ 1 := by
    have := Real.sqrt_le_sqrt hd1
    rwa [Real.sqrt_one] at this
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hd3pos : 0 < d ^ 3 := by positivity
  have hd3 : d ^ 3 ≤ d ^ 2 := pow_le_pow_of_le_one hd0.le hd1 (by norm_num)
  have hinv : (d ^ 2)⁻¹ ≤ (d ^ 3)⁻¹ := inv_anti₀ hd3pos hd3
  have hd3le : d ^ 3 ≤ 1 := pow_le_one₀ hd0.le hd1
  have hone : 1 ≤ (d ^ 3)⁻¹ := (one_le_inv₀ hd3pos).mpr hd3le
  have hdE3 : d * E3 ≤ (d ^ 2)⁻¹ := by
    have e : d * (d ^ 3)⁻¹ = (d ^ 2)⁻¹ := by
      field_simp
    calc d * E3 ≤ d * (d ^ 3)⁻¹ := mul_le_mul_of_nonneg_left h3b hd0.le
      _ = (d ^ 2)⁻¹ := e
  have hsE2 : Real.sqrt d * E2 ≤ E2 := mul_le_of_le_one_left h2 hs1
  nlinarith

/-- The pointwise envelope bound of the kernel `R`: `|R| ≤ C (d E₃ + √d E₂ + √d) ≤ 3 C d^{-3}`. -/
lemma sdfam_R_envelope {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) (C : ℝ) (x : Pos) :
    |C| * (d * sdyE 3 d x + Real.sqrt d * sdyE 2 d x + Real.sqrt d) ≤ |C| * (3 * (d ^ 3)⁻¹) := by
  obtain ⟨a2, b2, a3, b3⟩ := sdfam_E_bounds hd0 x
  exact mul_le_mul_of_nonneg_left (sdfam_delta_bound hd0 hd1 _ _ a2 b2 a3 b3) (abs_nonneg C)

end RieszChaos.ProofsB
