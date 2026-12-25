module

public import ChaosF.Section7.Proofs.SignedIncrRestoreSegmentInt
public import ChaosF.Section7.Proofs.SignedIncrFineSegment
public import ChaosF.Section7.Proofs.SignedIncrRestoreMixedSegment

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

theorem signed_restore_segment_ordinary {F : Pred} {N : ℕ} {Bs : ℕ → ℝ}
    (hζ : Cutoff F.E.ζ) (hε : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N)
    (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt) (x q : Pos)
    (a : ℝ) (ha : ‖q‖ ≤ a) :
    let D := fineK F.E F.Kt N
    ENNReal.ofReal ‖D (x+q)-D x‖ ≤ ENNReal.ofReal a *
      ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal ‖fderiv ℝ D (x+t • q)‖ := by
  let D := fineK F.E F.Kt N
  have ha₀ := (norm_nonneg q).trans ha
  change ENNReal.ofReal ‖D (x+q)-D x‖ ≤ _
  rw [signed_incr_fine_segment hζ hε hρ hsm x q,
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_Icc_eq_integral_Ioc.symm, ofReal_norm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  change ‖fderiv ℝ D (x+t • q) q‖ₑ ≤ ENNReal.ofReal a * ENNReal.ofReal ‖fderiv ℝ D (x+t • q)‖
  rw [←ENNReal.ofReal_mul ha₀,←ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (((fderiv ℝ D (x+t • q)).le_opNorm q).trans
    ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans_eq (mul_comm _ _)))

theorem signed_restore_segment_mixed {F : Pred} {N : ℕ} {Bs : ℕ → ℝ}
    (hζ : Cutoff F.E.ζ) (hε : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N)
    (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    (H : Pos → ℝ) (hHm : Measurable H) (hH : ∀ x, 0 ≤ H x)
    (x y q : Pos) (a W : ℝ) (hq : ‖q‖ ≤ a) (hW : 0 ≤ W) (l : ℝ)
    (hxy : ‖x-y‖ ≤ l)
    (hbound : ∀ v w, ‖v-w‖ ≤ l → a*‖fderiv ℝ (fineK F.E F.Kt N) v -
      fderiv ℝ (fineK F.E F.Kt N) w‖ ≤ W*(H v+H w)) :
    let D := fineK F.E F.Kt N
    ENNReal.ofReal ‖(D (x+q)-D x)-(D (y+q)-D y)‖ ≤
      ENNReal.ofReal W * ∫⁻ u in Icc (0:ℝ) 1,
        (ENNReal.ofReal (H (x+u • q))+ENNReal.ofReal (H (y+u • q))) := by
  let D := fineK F.E F.Kt N
  have hFTC (z : Pos) : D (z+q)-D z = ∫ u in Icc (0:ℝ) 1,fderiv ℝ D (z+u • q) q := by
    rw [signed_incr_fine_segment hζ hε hρ hsm z q,
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),integral_Icc_eq_integral_Ioc]
  refine signed_restore_mixed_segment D H hHm hH x y q a W hq hW
    (fun u _ => hbound _ _ ?_) (signed_restore_fine_segment_integrable hζ hε hρ hsm x q)
    (signed_restore_fine_segment_integrable hζ hε hρ hsm y q) (hFTC x) (hFTC y)
  simpa only [add_sub_add_right_eq_sub] using hxy

end ChaosF.S7
