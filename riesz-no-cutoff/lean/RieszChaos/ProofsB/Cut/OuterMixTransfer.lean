module

public import RieszChaos.ProofsB.Cut.OuterMixHolder
public import RieszChaos.ProofsB.Cut.NineProjection

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped InnerProductSpace ENNReal

theorem cut_outer_mix_transfer_eq (α b s : ℝ) (f : ℝ → Phase → ℝ) (i k : Phase) :
    midVelocityTransfer f s (fun z => ind_kout α f b s z k) i =
      -⟪velocityScore f s i,ind_kout α f b s i k⟫_ℝ := by
  have he : fderiv ℝ (fun v : Pos => ind_kout α f b s (i.1,v) k) i.2 = 0 := by
    change fderiv ℝ (fun _ : Pos => ind_kout α f b s i k) i.2 = 0
    simp
  unfold midVelocityTransfer
  simp [he,midVelocityBasis.sum_inner_mul_inner]

/-- Uniform column bound for the outer projection. The transferred
coefficient uses the score of the full density at every radius. -/
theorem cut_outer_mix_transfer (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ b : ℝ, ∀ k : Phase,
      (∫ i, |midVelocityTransfer (D.F N) s (fun z => ind_kout D.α (D.F N) b s z k) i|
        ∂vlasovMeasure (D.F N) s) ≤ C := by
  obtain ⟨C,hC,H⟩ := cut_outer_mix_holder D hm ha
  refine ⟨C,hC,?_⟩
  intro N hn s hs b k
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  apply ENNReal.toReal_le_of_le_ofReal hC
  refine (lintegral_mono ?_).trans (H N hn s hs b k)
  intro i
  apply ENNReal.ofReal_le_ofReal
  rw [Real.norm_eq_abs,abs_abs,cut_outer_mix_transfer_eq,abs_neg]
  exact abs_real_inner_le_norm _ _

end RieszChaos.ProofsB
