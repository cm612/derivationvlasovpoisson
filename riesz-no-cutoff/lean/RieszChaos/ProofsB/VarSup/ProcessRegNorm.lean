module

public import RieszChaos.ProofsB.VarSup.ProcessRegular
public import RieszChaos.Proofs.HSkernel

@[expose] public section

open MeasureTheory Filter

namespace RieszChaos.ProofsB

/-- The regularized quadratic kernel represents the covariance defect, with
its product-space squared norm equal to the operator's squared
Hilbert–Schmidt norm. -/
theorem varSup_reg_norm {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) (t : processTimeInterval T) :
    let μ := vlasovMeasure f 0
    let K := (varSupRegQuadratic hα hf hχ hR D).K t
    let A := A_t_R D.UR t
    RepresentsIntegralOperator K A ∧
      ∃ hA : IsHilbertSchmidt A, (∫ p, (K p.1 p.2)^2 ∂μ.prod μ) = hsNorm A hA ^ 2 := by
  intro μ K A
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hf
  have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hrep : RepresentsIntegralOperator K A := by
    intro a
    have h := D.represents_Pkernel 0 h0 t ht a
    filter_upwards [h, Lp.coeFn_neg (P_R D.UR 0 t a)] with x hx hneg
    change ((-(P_R D.UR 0 t a) : Lp ℝ 2 μ) : Phase → ℝ) x =
      ∫ y, -D.Pkernel 0 t x y * a y ∂μ
    rw [hneg]
    change -((P_R D.UR 0 t a : Lp ℝ 2 μ) : Phase → ℝ) x = _
    rw [hx]
    simp only [neg_mul, integral_neg, μ]
  have hm : Measurable (Function.uncurry K) := (varSupRegQuadratic hα hf hχ hR D).meas t
  obtain ⟨C, hC, hb⟩ := (varSupRegQuadratic hα hf hχ hR D).bounded t
  have hnorm (x y : Phase) : ‖K x y‖ ≤ C := by rw [Real.norm_eq_abs]; exact hb x y
  have hA : IsHilbertSchmidt A := Proofs.hk_isHS hm hnorm hrep
  refine ⟨hrep, hA, ?_⟩
  obtain ⟨ι, b, hbcount⟩ := Proofs.hk_exists_countable_basis μ
  let _ : Countable ι := hbcount
  calc
    (∫ p, (K p.1 p.2)^2 ∂μ.prod μ) = ∫ x, ∫ y, (K x y)^2 ∂μ ∂μ :=
      integral_prod _ (integrable_kernelSq_prod hm ⟨C, hC, hb⟩)
    _ = ‖Proofs.hlJ b A‖ ^ 2 := (Proofs.hk_norm_sq b hm hnorm hrep).symm
    _ = ‖Proofs.hlJ (hsBasis A hA) A‖ ^ 2 := Proofs.hl_norm_sq_basis hA b (hsBasis A hA)
    _ = hsNormSq A hA := Proofs.hl_norm_sq hA (hsBasis A hA)
    _ = hsNorm A hA ^ 2 := (hsNorm_sq A hA).symm

end RieszChaos.ProofsB
