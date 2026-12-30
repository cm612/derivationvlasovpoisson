module

public import RieszChaos.ProofsB.ZeroSub.ZstReferenceSection
public import RieszChaos.ProofsB.Lead.KrnA

/-! # Symmetric representatives with pointwise zero row and column means -/

@[expose] public section

open MeasureTheory Measure Filter Set RieszChaos.Proofs
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

theorem zst_rep_centre {μ : Measure Phase} [IsFiniteMeasure μ]
    {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hA : IsSelfAdjoint A)
    (h0 : KillsConstants A) {K : Phase → Phase → ℝ}
    (hm : Measurable (Function.uncurry K)) (hK : IsHilbertSchmidtKernel μ K)
    (hrep : RepresentsIntegralOperator K A) :
    ∃ P : Phase → Phase → ℝ, Measurable (Function.uncurry P) ∧ IsHilbertSchmidtKernel μ P ∧
      RepresentsIntegralOperator P A ∧ (∀ x y, P x y = P y x) ∧
      IsSeparatelyCentredKernel μ P := by
  classical
  let S (x y : Phase) := (K x y + K y x) / 2
  have hSm : Measurable (Function.uncurry S) :=
    (hm.add (hm.comp measurable_swap)).div_const _
  have hKt : IsHilbertSchmidtKernel μ (transposedKernel K) :=
    hK.comp_measurePreserving Measure.measurePreserving_swap
  have hS : IsHilbertSchmidtKernel μ S := by
    exact (memLp_congr_ae (Eventually.of_forall fun p => by
      change 2⁻¹ * (K p.1 p.2 + K p.2 p.1) = _
      simp only [Function.uncurry, S, div_eq_mul_inv, mul_comm])).mp ((hK.add hKt).const_mul (2 : ℝ)⁻¹)
  have hSt : ∀ x y, S x y = S y x := fun x y => by simp [S, add_comm]
  have hT := representsIntegralOperator_adjoint_of_hilbertSchmidt_proof hK hrep
  rw [← ContinuousLinearMap.star_eq_adjoint, hA.star_eq] at hT
  have hSr : RepresentsIntegralOperator S A := by
    intro u
    filter_upwards [hrep u, hT u, op_ae_memLp_section hK, op_ae_memLp_section hKt]
      with x hx ht hi hj
    have hEq : (fun y => S x y * u y) =
        fun y => ((K x y * u y) + (transposedKernel K x y * u y)) / 2 := by
      ext y
      simp only [S, transposedKernel]
      ring
    have hi' : Integrable (fun y => K x y * u y) μ := hi.integrable_mul (Lp.memLp u)
    have hj' : Integrable (fun y => transposedKernel K x y * u y) μ :=
      hj.integrable_mul (Lp.memLp u)
    rw [hEq, integral_div, integral_add hi' hj', ← hx, ← ht]
    ring
  let G : Set Phase := {x | ∫ y, S x y ∂μ = 0}
  have hGm : MeasurableSet G :=
    hSm.stronglyMeasurable.integral_prod_right'.measurable (measurableSet_singleton (0 : ℝ))
  have hG : ∀ᵐ x ∂μ, x ∈ G := by
    have hOne := hSr (Lp.const 2 μ 1)
    rw [h0 1] at hOne
    filter_upwards [hOne, Lp.coeFn_zero ℝ 2 μ] with x hx hz
    change (∫ y, S x y ∂μ) = 0
    rw [hz] at hx
    refine (integral_congr_ae ?_).trans hx.symm
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with y hy
    rw [show (Lp.const 2 μ (1 : ℝ)) y = 1 from hy, mul_one]
  let P (x y : Phase) := if x ∈ G ∧ y ∈ G then S x y else 0
  have hPm : Measurable (Function.uncurry P) :=
    hSm.ite (hGm.prod hGm) measurable_const
  have hPae : Function.uncurry P =ᵐ[μ.prod μ] Function.uncurry S := by
    filter_upwards [quasiMeasurePreserving_fst (μ := μ) (ν := μ) |>.ae hG,
      quasiMeasurePreserving_snd (μ := μ) (ν := μ) |>.ae hG] with p hp hq
    exact if_pos ⟨hp, hq⟩
  have hPr : RepresentsIntegralOperator P A := by
    intro u
    filter_upwards [hSr u, ae_ae_eq_of_ae_eq_uncurry hPae] with x hx hpair
    refine hx.trans (integral_congr_ae ?_)
    filter_upwards [hpair] with y hy
    rw [hy]
  have hPt (x y : Phase) : P x y = P y x := by
    simp [P, and_comm, hSt x y]
  have hrow (x : Phase) : (∫ y, P x y ∂μ) = 0 := by
    by_cases hx : x ∈ G
    · refine (integral_congr_ae ?_).trans hx
      filter_upwards [hG] with y hy
      exact if_pos ⟨hx, hy⟩
    · simp [P, hx]
  have hP : IsHilbertSchmidtKernel μ P := (memLp_congr_ae hPae).mpr hS
  exact ⟨P, hPm, hP, hPr, hPt, hrow,
    fun x => (integral_congr_ae (Eventually.of_forall fun y => hPt y x)).trans (hrow x)⟩

#print axioms zst_rep_centre

end RieszChaos.ProofsB
