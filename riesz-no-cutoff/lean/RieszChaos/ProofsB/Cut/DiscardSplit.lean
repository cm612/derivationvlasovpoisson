module

public import RieszChaos.ProofsB.Cut.ProjectionSum

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Finset
open scoped InnerProductSpace

noncomputable def cut_discard_outer (D : CutTrial) (N : ℕ) (s : ℝ) (z z' : Phase) :=
  D.χ (‖position z - position z'‖ / signRstar D.row N) * symbolKernel D.α (D.a N) s z z'

noncomputable def cut_discard_short (D : CutTrial) (N : ℕ) (s : ℝ) (z z' : Phase) :=
  D.χ (‖position z - position z'‖ / signA D.row N) * symbolKernel D.α (D.a N) s z z'

noncomputable def cut_discard_slow (D : CutTrial) (N : ℕ) (s : ℝ) (z z' : Phase) :=
  D.χ (‖velocity z - velocity z'‖ / signW D.row N) *
    (cut_discard_outer D N s z z' - cut_discard_short D N s z z')

theorem cut_discard_outer_symm (D : CutTrial) (N : ℕ) (s : ℝ) (z z' : Phase) :
    cut_discard_outer D N s z z' = cut_discard_outer D N s z' z := by
  unfold cut_discard_outer symbolKernel
  rw [norm_sub_rev (position z) (position z')]
  rw [show position z - position z' = -(position z' - position z) by abel,
    rieszKernel_neg, show D.a N s z - D.a N s z' = -(D.a N s z' - D.a N s z) by abel,
    inner_neg_left, inner_neg_right, neg_neg]

theorem cut_discard_cut_Q_eq (D : CutTrial) (N : ℕ) (s : ℝ) (z z' : Phase) :
    cut_Q D N s z z' = cut_discard_outer D N s z z' -
      cut_discard_short D N s z z' - cut_discard_slow D N s z z' := by
  unfold cut_Q cut_discard_slow cut_discard_outer cut_discard_short symbolKernel predictionForce
  rw [real_inner_smul_right]
  ring

/-- The discarded kernel consists of the short and slow parts and the
fluctuating and constant projections. -/
theorem cut_discard_difference (D : CutTrial) (N : ℕ) (s : ℝ) (z z' : Phase) :
    let μ := vlasovMeasure (D.F N) s
    let J := fun x => ∫ w, cut_discard_outer D N s x w ∂μ
    let m := ∫ x, J x ∂μ
    cut_small D N s z z' - cut_Q D N s z z' =
      cut_discard_short D N s z z' + cut_discard_slow D N s z z' -
        ((J z - m) + (J z' - m)) - m := by
  intro μ J m
  have hs : (∫ w, cut_discard_outer D N s w z' ∂μ) = J z' := by
    unfold J
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => cut_discard_outer_symm D N s w z')
  unfold cut_small separatelyCentredKernel
  change cut_discard_outer D N s z z' - J z -
    (∫ w, cut_discard_outer D N s w z' ∂μ) + m - cut_Q D N s z z' = _
  rw [hs, cut_discard_cut_Q_eq]
  ring

theorem cut_discard_average_add {N : ℕ} (A B : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun x y => A x y + B x y) Z =
      pairKernelAverage A Z + pairKernelAverage B Z := by
  unfold pairKernelAverage
  simp_rw [ite_add_zero, Finset.sum_add_distrib, mul_add]

theorem cut_discard_average_sub {N : ℕ} (A B : Phase → Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun x y => A x y - B x y) Z =
      pairKernelAverage A Z - pairKernelAverage B Z := by
  unfold pairKernelAverage
  have he (i j : Fin N) : (if i < j then A (Z i) (Z j) - B (Z i) (Z j) else 0) =
      (if i < j then A (Z i) (Z j) else 0) - (if i < j then B (Z i) (Z j) else 0) := by
    split <;> simp_all
  simp_rw [he, Finset.sum_sub_distrib, mul_sub]

theorem cut_discard_observable (D : CutTrial) (N : ℕ) (s : ℝ) (Z : Config N) :
    let μ := vlasovMeasure (D.F N) s
    let J := fun x => ∫ w, cut_discard_outer D N s x w ∂μ
    let m := ∫ x, J x ∂μ
    pairKernelAverage (cut_small D N s) Z - pairKernelAverage (cut_Q D N s) Z =
      pairKernelAverage (cut_discard_short D N s) Z + pairKernelAverage (cut_discard_slow D N s) Z -
        ((N : ℝ)⁻¹ * ((N : ℝ) - 1) * ∑ i, (J (Z i) - m)) -
        pairKernelAverage (fun _ _ => m) Z := by
  intro μ J m
  rw [← cut_discard_average_sub]
  simp_rw [cut_discard_difference]
  rw [cut_discard_average_sub, cut_discard_average_sub, cut_discard_average_add, cut_projection_sum]

end RieszChaos.ProofsB
