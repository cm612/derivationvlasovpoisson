module

public import ChaosF.Section7.Proofs.ArrTubeMatch
public import ChaosF.Section7.Proofs.ArrTubeGrid
public import ChaosF.Section7.Proofs.ArrGridCombine

/-! # Interpolation between the parameter tests -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 MeasureTheory Classical

theorem arr_tube_vol_double {N : ℕ} {y u Y U : ℝ}
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hY : y ≤ Y) (hY' : Y ≤ 2*y)
    (hU : 0 ≤ U) (hU' : U ≤ 2*u) (hc : y ≤ scTau N → Y ≤ scTau N) :
    arr_tube_vol N Y U ≤ 64 * arr_tube_vol N y u := by
  have ht : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold arr_tube_vol
  by_cases h : y ≤ scTau N
  · rw [ite_eq_left h,ite_eq_left (hc h)]
    have hm : min 1 (U^4) ≤ 16*min 1 (u^4) := by
      rcases le_total 1 (u^4) with hu'|hu'
      · rw [min_eq_left hu']
        exact (min_le_left _ _).trans (by norm_num)
      rw [min_eq_right hu']
      exact (min_le_right _ _).trans ((pow_le_pow_left₀ hU hU' 4).trans_eq (by ring))
    calc
      _ ≤ scTau N*(2*y)^2*(16*min 1 (u^4)) := by gcongr; exact hy.trans hY
      _ = _ := by ring
  rw [ite_eq_right h,ite_eq_right (show ¬ Y ≤ scTau N from fun he => h (hY.trans he))]
  exact (pow_le_pow_left₀ (hy.trans hY) hY' 3).trans (by nlinarith [show 0 ≤ y^3 by positivity])

theorem arr_tube_round {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {Z : Config N}
    {D D' : Finset (Fin N)} {κ Λ A z z' y y' u u' : ℝ}
    (h : arr_MatchAt F L b Z D' κ Λ (A*arr_tube_vol N y' u') z' y' u')
    (hd : D' ⊆ D) (hκ : 0 ≤ κ) (hΛ : 0 ≤ Λ) (hA : 0 ≤ A)
    (hz : 0 ≤ z) (hzz : z ≤ z') (hzz' : z' ≤ 2*z)
    (hy : 0 ≤ y) (hu : 0 ≤ u) (hY : y ≤ y') (hY' : y' ≤ 2*y)
    (hU : 0 ≤ u') (hU' : u' ≤ 2*u) (hc : y ≤ scTau N → y' ≤ scTau N)
    (huu : u ≤ u' ∨ 1 ≤ u') :
    arr_MatchAt F L b Z D κ (Λ*(1+256*A)) (arr_tube_vol N y u) z y u := by
  have hv := arr_tube_vol_double hy hu hY hY' hU hU' hc
  have hv₀ := arr_tube_vol_nonneg (N:=N) hy u
  have hv₁ := arr_tube_vol_nonneg (N:=N) (hy.trans hY) u'
  refine arr_match_mono h hd hκ (le_mul_of_one_le_right hΛ (by linarith))
    ?_ hzz ?_ hY huu
  · calc
      _ ≤ Λ*(A*(64*arr_tube_vol N y u)) := by gcongr
      _ = Λ*(64*A)*arr_tube_vol N y u := by ring
      _ ≤ _ := by gcongr; linarith
  · calc
      _ ≤ Λ*(2*z)^2*(A*(64*arr_tube_vol N y u)) := by gcongr; exact hz.trans hzz
      _ = Λ*(256*A)*z^2*arr_tube_vol N y u := by ring
      _ ≤ _ := by gcongr; linarith

end ChaosF.Proofs
