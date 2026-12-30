module

public import RieszChaos.ProofsB.Schatten4Majorant

/-! # A bounded spatial probability has a uniform inverse-square potential -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory
open scoped ENNReal

/-- The singular contribution costs the spatial density cap, and the
far contribution costs only total mass. -/
theorem infoGram_bounded_spatial_potential (ρ : Pos→ℝ) (hm : Measurable ρ)
    (hρ₀ : ∀ y,0≤ρ y) (hρ : Integrable ρ) (hMass : (∫ y,ρ y)=1)
    {F : ℝ} (hF : 0≤F) (hcap : ∀ y,ρ y≤F) (x : Pos) :
    Integrable (fun y : Pos=>ρ y*‖x-y‖^(-(2:ℝ))) ∧
      (∫ y : Pos,ρ y*‖x-y‖^(-(2:ℝ)))≤F*(4*Real.pi)+1 := by
  let B := ball x 1
  let q (y : Pos) := B.indicator (fun p=>‖x-p‖^(-(2:ℝ))) y
  let H (y : Pos) := F*q y+ρ y
  have hI : Integrable q :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_ball_shift_norm_rpow_neg_two x)
  have hH : Integrable H := (hI.const_mul F).add hρ
  have hm' : Measurable (fun y : Pos=>‖x-y‖^(-(2:ℝ))) := by fun_prop
  have hpt (y : Pos) : ρ y*‖x-y‖^(-(2:ℝ))≤H y := by
    have hp : 0≤‖x-y‖^(-(2:ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    by_cases hy : y∈B
    · dsimp only [H,q]
      rw [indicator_of_mem hy]
      exact (mul_le_mul_of_nonneg_right (hcap y) hp).trans (le_add_of_nonneg_right (hρ₀ y))
    · have h1 : 1≤‖x-y‖ := by
        exact le_of_not_gt (by simpa only [B,mem_ball,dist_eq_norm,norm_sub_rev] using hy)
      have h2 : ‖x-y‖^(-(2:ℝ))≤1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
      dsimp only [H,q]
      rw [indicator_of_notMem hy,mul_zero,zero_add]
      exact mul_le_of_le_one_right (hρ₀ y) h2
  have hi' : Integrable (fun y : Pos=>ρ y*‖x-y‖^(-(2:ℝ))) := by
    apply Integrable.mono' hH (hm.mul hm').aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y=>by
      change ‖ρ y*‖x-y‖^(-(2:ℝ))‖≤H y
      rw [Real.norm_of_nonneg (mul_nonneg (hρ₀ y) (Real.rpow_nonneg (norm_nonneg _) _))]
      exact hpt y
  refine ⟨hi',(integral_mono hi' hH hpt).trans_eq ?_⟩
  change (∫ y,F*q y+ρ y)=_
  rw [integral_add (hI.const_mul F) hρ,integral_const_mul,hMass]
  unfold q B
  rw [integral_indicator measurableSet_ball,integral_ball_norm_rpow_neg_two]

end RieszChaos.ProofsB
