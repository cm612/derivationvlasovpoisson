module

public import RieszChaos.ProofsB.IndDBnd0
public import RieszChaos.ProofsB.IndCMom
public import RieszChaos.ProofsB.Mid.MidUniformRawL2

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos
open scoped ENNReal

set_option maxHeartbeats 620000 in
theorem cut_sub_hint_average {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)]
    {H : Phase → Phase → ℝ} (hm : Measurable (Function.uncurry H))
    (hc : IsSeparatelyCentred (vlasovMeasure f s) H)
    {h r d C : ℝ} (hh : 0 < h) (hr : 0 < r) (hC : 0 ≤ C)
    (hL : ∀ x, (∫⁻ y, ENNReal.ofReal (H x y ^ 2) ∂vlasovMeasure f s) ≤
      ENNReal.ofReal (C^2*h*r^(2*d))) :
    let V := pairKernelAverage (N := N) (fun x y => h⁻¹ * H x y)
    Integrable V (productLaw f s N) ∧
      (∫ X, |V X| ∂productLaw f s N) ≤ C*h^(-(1/2:ℝ))*r^d := by
  intro V
  let μ := vlasovMeasure f s
  let _ : IsProbabilityMeasure μ := ‹IsProbabilityMeasure (vlasovMeasure f s)›
  let Q (x y : Phase) := h⁻¹ * H x y
  let M := C*h^(-(1/2:ℝ))*r^d
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hQm : Measurable (Function.uncurry Q) := measurable_const.mul hm
  have hs (x : Phase) : (∫⁻ y, ENNReal.ofReal (Q x y ^ 2) ∂μ) ≤ ENNReal.ofReal (M^2) := by
    have he (y : Phase) : ENNReal.ofReal (Q x y ^ 2) =
        ENNReal.ofReal ((h⁻¹)^2) * ENNReal.ofReal (H x y ^ 2) := by
      unfold Q
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [he]
    have hhM : ((h⁻¹)^2)*(C^2*h*r^(2*d)) = M^2 := by
      have e₁ : (h ^ (-(1 / 2 : ℝ))) ^ 2 = h⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
        norm_num
        exact Real.rpow_neg_one h
      have e₂ : (r ^ d) ^ 2 = r ^ (2 * d) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        ring_nf
      dsimp [M]
      rw [mul_pow,mul_pow,e₁,e₂]
      field_simp [hh.ne']
    have hm' : Measurable (fun y => ENNReal.ofReal (H x y ^ 2)) :=
      ((show Measurable (H x) from hm.comp (measurable_const.prodMk measurable_id)).pow_const 2).ennreal_ofReal
    rw [lintegral_const_mul _ hm']
    refine ((mul_le_mul' le_rfl (hL x) : ENNReal.ofReal ((h⁻¹)^2) * _ ≤ _)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _),hhM]
  have hsq : (∫⁻ p : Phase × Phase, ENNReal.ofReal (Q p.1 p.2 ^ 2) ∂(μ.prod μ)) ≤
      ENNReal.ofReal (M^2) := by
    have hqm : Measurable (fun p : Phase × Phase => ENNReal.ofReal (Q p.1 p.2 ^ 2)) :=
      (hQm.pow_const 2).ennreal_ofReal
    rw [lintegral_prod _ hqm.aemeasurable]
    exact (lintegral_mono hs).trans_eq (by simp)
  have hI : Integrable (fun p : Phase × Phase => Q p.1 p.2 ^ 2) (μ.prod μ) := by
    refine ⟨(hQm.pow_const 2).aestronglyMeasurable,?_⟩
    have he (p : Phase × Phase) : ‖Q p.1 p.2 ^ 2‖ₑ = ENNReal.ofReal (Q p.1 p.2 ^ 2) := by
      rw [Real.eNorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg _)]
    change (∫⁻ p : Phase × Phase, ‖Q p.1 p.2 ^ 2‖ₑ ∂(μ.prod μ)) < ⊤
    simp_rw [he]
    exact hsq.trans_lt ENNReal.ofReal_lt_top
  have hQc : IsSeparatelyCentred μ Q := by
    constructor <;> intro x <;> unfold Q <;> rw [integral_const_mul]
    · rw [hc.1 x,mul_zero]
    · rw [hc.2 x,mul_zero]
  have hmem := indc_pairAvg_memLp (N := N) μ Q hQm hI
  have hL2 := indc_pairAvg_L2 (N := N) μ Q hQm hI hQc.2 hQc.1 hM hsq
  let _ : IsProbabilityMeasure (productLaw f s N) := isProbabilityMeasure_productLaw ‹IsProbabilityMeasure (vlasovMeasure f s)›
  have hmem' : MemLp V 2 (productLaw f s N) := hmem
  have h₂ := (memLp_two_iff_integrable_sq hmem'.aestronglyMeasurable).mp hmem'
  have hJ := indd_l1_le_l2 (productLaw f s N) V hmem'
  have hnorm : Real.sqrt (∫ X,V X ^ 2 ∂productLaw f s N) ≤ M := by
    have he := mid_real_L2_eq V hmem'.aestronglyMeasurable h₂
    unfold productLaw productMeasure oneParticleMeasure at he ⊢
    rw [he]
    exact ENNReal.toReal_le_of_le_ofReal hM hL2
  refine ⟨hmem'.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2),?_⟩
  have hp : 0 ≤ ∫ X,V X ^ 2 ∂productLaw f s N := integral_nonneg fun _ => sq_nonneg _
  exact le_trans ((Real.le_sqrt (integral_nonneg fun _ => abs_nonneg _) hp).2 hJ) hnorm

end RieszChaos.ProofsB
