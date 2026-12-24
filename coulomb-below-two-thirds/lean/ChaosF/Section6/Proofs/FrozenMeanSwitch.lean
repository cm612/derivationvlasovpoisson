module
public import ChaosF.Section6.Proofs.FrozenMeanScoreError
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace ChaosF.S6
open Set Metric
open scoped NNReal

/-- The fixed smooth speed switch has a single global Lipschitz constant:
its derivative vanishes off the compact transition interval. -/
theorem frozen_speed_switch_lip (P : Prof) (hP : P.Ok) :
    ∃ L : ℝ≥0, LipschitzWith L P.ω := by
  have hω := hP.ω.1
  have hc : Continuous (fun x => ‖fderiv ℝ P.ω x‖) := (hω.continuous_fderiv (by simp)).norm
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a:=(1:ℝ)) (b:=2)).image hc).bddAbove
  let L : ℝ≥0 := ⟨max 0 M,le_max_left _ _⟩
  refine ⟨L,lipschitzWith_of_nnNorm_fderiv_le (hω.differentiable (by simp)) ?_⟩
  intro x
  have hD : ‖fderiv ℝ P.ω x‖≤L := by
    by_cases hx : x∈Icc (1:ℝ) 2
    · exact (hM ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · have hx' : x<1 ∨ 2<x := by
        by_cases ha : x<1
        · exact Or.inl ha
        · exact Or.inr (lt_of_not_ge fun hh => hx ⟨le_of_not_gt ha,hh⟩)
      rcases hx' with h₁|h₂
      · have hh : P.ω =ᶠ[nhds x] (fun _ => 0) := by
          filter_upwards [Iio_mem_nhds h₁] with y hy using hP.ω.2.2.1 y (le_of_lt hy)
        simp only [hh.fderiv_eq,fderiv_fun_const,norm_zero]
        exact L.coe_nonneg
      · have hh : P.ω =ᶠ[nhds x] (fun _ => 1) := by
          filter_upwards [Ioi_mem_nhds h₂] with y hy using hP.ω.2.2.2 y (le_of_lt hy)
        simp only [hh.fderiv_eq,fderiv_fun_const,norm_zero]
        exact L.coe_nonneg
  exact_mod_cast hD

/-- Changing the score and its switch is separated into two terms:
the switch variation is multiplied by the *coarse* relative score. -/
theorem frozen_switch_score_compare (α α₀ : ℝ) (v v₀ : Pos) (e₁ e₂ B : ℝ)
    (hα : 0≤α) (hα' : α≤1) (hαδ : |α-α₀| ≤ e₁)
    (hvδ : ‖v-v₀‖≤e₂) (hv : ‖v₀‖≤B) (he₁ : 0≤e₁) :
    ‖α • v-α₀ • v₀‖ ≤ e₂+e₁*B := by
  have he : α • v-α₀ • v₀ = α • (v-v₀)+(α-α₀) • v₀ := by
    rw [smul_sub,sub_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hα,Real.norm_eq_abs (α-α₀)]
  exact add_le_add ((mul_le_mul_of_nonneg_left hvδ hα).trans (mul_le_of_le_one_left
      ((norm_nonneg _).trans hvδ) hα'))
    (mul_le_mul hαδ hv (norm_nonneg _) he₁)

end ChaosF.S6
