module
public import ChaosF.Section7.Proofs.CurShiftRadial
public import ChaosF.Section2.Proofs.ExtKernel

@[expose] public section
namespace ChaosF.Proofs
open RepulsiveChaos
open scoped NNReal

/-- The actual exterior force agrees with the generic bounded radial
formula, and has the weighted shift bound at scale r. The core profile
does not enter the constant. -/
theorem cur_shift_exterior_difference {χ ζ : ℝ→ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    (ε r : ℝ) (hε : 0<ε) (hr : 0<r) (hεr : ε≤r/16)
    (L : ℝ≥0) (hLip : LipschitzWith L χ) (x z : Pos) (hxz : ‖x-z‖≤r/8) :
    ‖outForce χ ζ ε r x-outForce χ ζ ε r z‖≤
      64*(64+4*(L:ℝ))*‖x-z‖/(max r ‖z‖)^3 := by
  let a := fun w : Pos=>1-χ (‖w‖/(r/4))
  have ha (w : Pos) : 0≤a w ∧ a w≤1 := by unfold a; have H := hχ.range (‖w‖/(r/4)); exact ⟨by linarith [H.2],by linarith [H.1]⟩
  have hLip' (x y : Pos) : |a x-a y|≤4*(L:ℝ)*‖x-y‖/r := by
    have H := hLip.dist_le_mul (‖x‖/(r/4)) (‖y‖/(r/4))
    rw [Real.dist_eq,Real.dist_eq] at H
    unfold a
    rw [show 1-χ (‖x‖/(r/4))-(1-χ (‖y‖/(r/4)))= -(χ (‖x‖/(r/4))-χ (‖y‖/(r/4))) by ring,abs_neg]
    refine H.trans ?_
    rw [←sub_div,abs_div,abs_of_nonneg (by positivity : 0≤r/4)]
    have hnorm : |‖x‖-‖y‖|≤‖x-y‖ := abs_norm_sub_norm_le _ _
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnorm (by positivity)) L.coe_nonneg).trans_eq (by ring)
  have haout (w : Pos) (hw : r/2≤‖w‖) : a w=1 := by
    have h₂ : (2:ℝ)≤‖w‖/(r/4) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    unfold a
    rw [hχ.outer _ h₂,sub_zero]
  have he (w : Pos) : outForce χ ζ ε r w=a w • (((max (r/4) ‖w‖)^3)⁻¹ • w) := by
    by_cases hw : ‖w‖≤r/4
    · rw [xt_out_zero hχ hr hw]
      have hinner : χ (‖w‖/(r/4))=1 := hχ.inner _ ((div_le_one (by positivity)).mpr hw)
      unfold a
      rw [hinner,sub_self,zero_smul]
    · rw [xt_out_factor,xt_coreForce_far hζ hε (by linarith : ε≤‖w‖),max_eq_right (le_of_not_ge hw)]
  rw [he,he]
  exact cur_shift_radial_difference a r (4*(L:ℝ)) hr (by positivity) ha hLip' haout x z hxz

end ChaosF.Proofs
