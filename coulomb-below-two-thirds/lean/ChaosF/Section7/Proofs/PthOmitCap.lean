module

public import ChaosF.Section7.Proofs.PthCompareBudget
public import ChaosF.Section7.Proofs.PthCompareCard

@[expose] public section

namespace ChaosF.Proofs
open Set S6 S7

private theorem pth_omit_uw_cap {N : ℕ} (F : Pred) (L : Restart N) (X : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (b : Bool) (κ z : ℝ) (J : Set ℝ) (i j : Fin N)
    (hε : 0 < F.E.ε N) (hz : F.E.ε N ≤ z) :
    Uw F L b X y κ z J i j ≤ sStar2 F.E N := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  unfold Uw sStar2
  split
  · exact div_le_div_of_nonneg_left hq hε hz
  · exact div_nonneg hq hε.le

/-- A count of pairs controls their weighted work using the core and shell bounds. -/
theorem pth_omit_cap {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (S : Finset (Fin N)) {κ A B Λ : ℝ} (hN : 2 ≤ N)
    (hp : F.P.Ok) (ho : L.Ok F Λ) (hβ : BetaRange F.E.β) (hA : 0 ≤ A)
    (Q : Fin N → Fin N → Prop) (hQ : pth_total S Q (fun _ _ => 1) ≤ B)
    (hw : ∀ b, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |pairWork F L Z U b i j| ≤
      A * ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z
        (Icc L.I.b L.T') i j) (b : Bool) :
    pth_total S Q (pth_pair_cost F L Z U b) ≤ 8 * A * logScale N * B * sStar2 F.E N := by
  let C := A * (8 * logScale N) * sStar2 F.E N
  let X := Z (L.I.from' b)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hs : 0 ≤ sStar2 F.E N := div_nonneg hq hε.le
  have hlog : 0 ≤ logScale N := zero_le_one.trans (st_logScale_one hN)
  have hC : 0 ≤ C := by unfold C; positivity
  have hpoint (i j : Fin N) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
      pth_pair_cost F L Z U b i j ≤ C := by
    have hm : S7.mu F L Z b i j ∈ Icc (0 : ℝ) 1 := cap_mult_unit _ _ hp i j
    have hk : S7.mk F L Z b i j ∈ Icc (0 : ℝ) 1 := pi_mark_unit _ _ hp _ ho.em_mem i j
    have hweight : S7.mu F L Z b i j * S7.mk F L Z b i j ≤ 1 := by
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right hm.2 hk.1).trans (show 1 * S7.mk F L Z b i j ≤ 1 by simpa using hk.2)
    calc
      _ ≤ |pairWork F L Z U b i j| := mul_le_of_le_one_left (abs_nonneg _) hweight
      _ ≤ A * ∑ z ∈ shells F.E N, Uw F L b X (yv F L Z U b) κ z (Icc L.I.b L.T') i j :=
        hw b i hi j hj hij
      _ ≤ A * ∑ _z ∈ shells F.E N, sStar2 F.E N := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact Finset.sum_le_sum fun z hz =>
          pth_omit_uw_cap F L X (yv F L Z U b) b κ z (Icc L.I.b L.T') i j hε
            (pth_work_shell_range F hN hβ z hz).1
      _ = A * ((shells F.E N).card * sStar2 F.E N) := by simp [nsmul_eq_mul]
      _ ≤ C := (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pth_compare_card F hN hβ) hs) hA).trans_eq (by unfold C; ring)
  calc
    _ ≤ pth_total S Q (fun _ _ => C * 1) := by
      apply pth_total_mono
      intro i hi j hj hij _
      simpa only [mul_one] using hpoint i j hi hj hij
    _ = C * pth_total S Q (fun _ _ => 1) := pth_total_mul _ _ _ _
    _ ≤ C * B := mul_le_mul_of_nonneg_left hQ hC
    _ = _ := by unfold C; ring

end ChaosF.Proofs
