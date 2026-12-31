module
public import RieszChaos.ProofsB.Cut.MixJetCommonShift
public import RieszChaos.ProofsB.Cut.MixJetImpulseRows
public import RieszChaos.ProofsB.Cut.MixJetImpulseCentring
public import RieszChaos.ProofsB.Cut.MixShiftMeas
public import RieszChaos.ProofsB.Mid.MidN5Physical

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Filter
open scoped ENNReal Interval

theorem cut_mix_shift_impulse_bound (D : CutTrial) {N : ℕ} {L c B ν s : ℝ}
    [IsProbabilityMeasure (vlasovMeasure (D.F N) s)] (hL : 0 < L)
    (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν) (w : ℝ → ℝ)
    (hwb : ∀ u ∈ Icc 0 L, |w u| ≤ 1) (i k : Phase) :
    ‖∫ u in (0:ℝ)..L, w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s i k‖ ≤
      2*L*c^(-D.α) := by
  let μ := vlasovMeasure (D.F N) s
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u=>w u • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ (s+u) s i k)
    (C := 2*c^(-D.α)) (a := 0) (b := L)
  refine (h ?_).trans_eq (by rw [sub_zero,abs_of_pos hL]; ring)
  intro u hu
  rw [uIoc_of_le hL.le] at hu
  let R := rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s
  have hR := norm_rawKernel_le_cpow D.hα.pos D.hχ (hc.trans_le hcB) hc hν hcB D.flow.Φ (s+u) s
  have hm' : ‖∫ y,R i y ∂μ‖ ≤ c^(-D.α) :=
    (norm_integral_le_integral_norm _).trans (by
      simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun _=>norm_nonneg _)
        (integrable_const _) (ae_of_all _ (hR i)))
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hwb u ⟨hu.1.le,hu.2⟩)).trans
    ((norm_sub_le _ _).trans ((add_le_add (hR i k) hm').trans_eq (by ring)))

theorem cut_mix_shift_product_bound {μ : Measure Phase} {A U : Phase → Pos} {B lam : ℝ}
    (hl : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hi : Integrable (fun i => ‖A i‖^2) μ) (hj : Integrable (fun i => ‖U i‖^2) μ)
    (ha : (∫ i, ‖A i‖^2 ∂μ) ≤ B) (hu : (∫ i, ‖U i‖^2 ∂μ) ≤ B) :
    (∫ i, ‖lam • A i‖ * ‖U i‖ ∂μ) ≤ B := by
  have hp (i : Phase) : ‖lam • A i‖ * ‖U i‖ ≤ (‖A i‖^2+‖U i‖^2)/2 := by
    rw [norm_smul,Real.norm_of_nonneg hl]
    refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hl1) (norm_nonneg _)).trans ?_
    nlinarith [sq_nonneg (‖A i‖ - ‖U i‖)]
  have H := integral_mono_of_nonneg (ae_of_all μ fun i => mul_nonneg (norm_nonneg (lam • A i)) (norm_nonneg (U i)))
    ((hi.add hj).div_const 2) (ae_of_all _ hp)
  refine H.trans ?_
  change (∫ i, (‖A i‖^2+‖U i‖^2)/2 ∂μ) ≤ _
  rw [integral_div,integral_add hi hj]
  linarith

end RieszChaos.ProofsB
