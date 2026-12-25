module

public import ChaosF.Section7.Proofs.SignedIncrAbsolute

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped NNReal Topology

theorem signed_restore_cutoff_lip (φ : ℝ → ℝ) (hφ : RadialCutoff φ) :
    ∃ K : ℝ≥0, LipschitzWith K φ := by
  have hc : Continuous (fun x => ‖fderiv ℝ φ x‖) := (hφ.smooth.continuous_fderiv (by simp)).norm
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a:=(1:ℝ)) (b:=2)).image hc).bddAbove
  let K : ℝ≥0 := ⟨max 0 M,le_max_left _ _⟩
  refine ⟨K,lipschitzWith_of_nnNorm_fderiv_le (hφ.smooth.differentiable (by simp)) ?_⟩
  intro x
  have hD : ‖fderiv ℝ φ x‖ ≤ K := by
    by_cases hx : x∈Icc (1:ℝ) 2
    · exact (hM ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · have hx' : x<1 ∨ 2<x := by
        by_cases ha : x<1
        · exact Or.inl ha
        · exact Or.inr (lt_of_not_ge fun hh => hx ⟨le_of_not_gt ha,hh⟩)
      rcases hx' with h₁|h₂
      · have hh : φ =ᶠ[nhds x] (fun _ => 1) := by
          filter_upwards [Iio_mem_nhds h₁] with y hy using hφ.inner y (le_of_lt hy)
        simp only [hh.fderiv_eq,fderiv_fun_const,norm_zero]
        exact K.coe_nonneg
      · have hh : φ =ᶠ[nhds x] (fun _ => 0) := by
          filter_upwards [Ioi_mem_nhds h₂] with y hy using hφ.outer y (le_of_lt hy)
        simp only [hh.fderiv_eq,fderiv_fun_const,norm_zero]
        exact K.coe_nonneg
  exact_mod_cast hD

end ChaosF.S7
