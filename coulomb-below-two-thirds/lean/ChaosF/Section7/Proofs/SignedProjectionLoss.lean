module

public import ChaosF.Section7.Proofs.SignedClippedImpulse

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory

/-- Projection changes the pointwise source only past the clipping
radius; its mean cost is controlled by the unprojected second moment. -/
theorem signed_projection_change (T : ℝ) (hT : 0 < T) (x : Phase) :
    ‖x-rproj T x‖ ≤ ‖x‖^2/T := by
  by_cases hx : x=0
  · simp [hx,rproj]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    by_cases h : ‖x‖ ≤ T
    · rw [rproj,min_eq_left ((le_div_iff₀ hxn).mpr (by simpa using h)),one_smul,sub_self,norm_zero]
      positivity
    · have ht : T ≤ ‖x‖ := le_of_not_ge h
      rw [rproj,min_eq_right ((div_le_one hxn).mpr ht),
        show x-(T/‖x‖) • x=(1-T/‖x‖) • x by rw [sub_smul,one_smul],
        norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hxn).mpr ht))]
      apply (le_div_iff₀ hT).mpr
      have hq : 0 ≤ T/‖x‖ := div_nonneg hT.le hxn.le
      have hb : (1-T/‖x‖)*‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hb hT.le,mul_le_mul_of_nonneg_left ht (norm_nonneg x)]

theorem signed_projection_tail (T : ℝ) (hT : 0 ≤ T) (x : Phase) :
    (if T < ‖x‖ then T^2 else 0) ≤ ‖x‖^2 := by
  split_ifs with hx
  · exact pow_le_pow_left₀ hT hx.le 2
  · exact sq_nonneg _

theorem signed_projection_mean_change {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (T : ℝ) (hT : 0 < T) (X : α → Phase)
    (hX : Integrable X μ) (hX' : Integrable (fun z => rproj T (X z)) μ)
    (hX₂ : Integrable (fun z => ‖X z‖^2) μ) :
    ‖(∫ z, X z ∂μ)-(∫ z, rproj T (X z) ∂μ)‖ ≤ (∫ z, ‖X z‖^2 ∂μ)/T := by
  rw [←integral_sub hX hX']
  refine (norm_integral_le_integral_norm _).trans ?_
  have hh := integral_mono (hX.sub hX').norm (hX₂.div_const T)
    (fun z => signed_projection_change T hT (X z))
  rw [integral_div] at hh
  exact hh

end ChaosF.S7
