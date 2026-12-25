module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section3.Proofs.SparseCells

/-! # Part F, Section 9: the loss in the short-interval occupation estimate (L10125–10150) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 (Pm xT xD xr xo)

private lemma lngB_occ_loss_absorb (A : ℝ) (m : ℕ) {e e' : ℝ} (he : e < e') :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      A * logScale N ^ m * sc e N ≤ (1 / 2) * sc e' N := by
  obtain ⟨N₀, hN₀⟩ := pth_log_small A (e' - e) m (sub_pos.mpr he)
  refine ⟨N₀, fun N hN' hN => ?_⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb := (div_le_iff₀ (Real.rpow_pos_of_pos hn (e' - e))).mp (hN₀ N hN')
  calc
    _ ≤ ((1 / 2) * sc (e' - e) N) * sc e N :=
      mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hn.le _)
    _ = _ := by unfold sc; rw [mul_assoc, ← Real.rpow_add hn, sub_add_cancel]

theorem lngB_occ_loss (P : Pm) (hp : 0 < P.C) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β, BetaRange β →
      let ε := coreRadius β N
      let E := (2 * P.Lc N) * ((2 * P.Lc N) * (2 * Real.pi * (2 * ε) / sc xr N)) +
        4 * (8 * (10000 * P.Lc N * N) * sc (xT + xD) N ^ 3) * (2 * Real.pi * ε / sc xo N)
      E ≤ sc (-(3 / 5)) N ∧
      E ≤ C * (logScale N ^ m * (ε / sc xr N + N * sc (3 * (xT + xD)) N * ε / sc xo N)) := by
  let A := 16 * Real.pi * P.C ^ 2
  let B := 640000 * Real.pi * P.C
  let C := A + B + 1
  let m := 2 * P.mc
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  obtain ⟨N₁, h₁⟩ := lngB_occ_loss_absorb A m (e := -613602 * eta) (e' := -(3 / 5)) (by norm_num [eta])
  obtain ⟨N₂, h₂⟩ := lngB_occ_loss_absorb B m (e := -651901 * eta) (e' := -(3 / 5)) (by norm_num [eta])
  refine ⟨C, hC, m, max N₁ N₂, ?_⟩
  intro N hlarge hN β hβ ε E
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hlog := st_logScale_one hN
  let L := logScale N ^ m
  let L' := logScale N ^ P.mc
  let X := ε / sc xr N
  let Y := (N : ℝ) * sc (3 * (xT + xD)) N * ε / sc xo N
  have hL' : L' ≤ L := pow_le_pow_right₀ hlog (by dsimp [m]; omega)
  have hL0 : 0 ≤ L := pow_nonneg (zero_le_one.trans hlog) _
  have hX0 : 0 ≤ X := div_nonneg (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hn.le _)
  have hY0 : 0 ≤ Y := by
    dsimp only [Y]
    unfold sc
    exact div_nonneg (mul_nonneg (mul_nonneg hn.le (Real.rpow_nonneg hn.le _))
      (Real.rpow_nonneg hn.le _)) (Real.rpow_nonneg hn.le _)
  have hX : X ≤ sc (-613602 * eta) N := by
    change sc (-β) N / sc xr N ≤ _
    unfold sc
    rw [← Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xr, eta]; linarith [hβ.1])
  have hY : Y ≤ sc (-651901 * eta) N := by
    change (N : ℝ) * sc (3 * (xT + xD)) N * sc (-β) N / sc xo N ≤ _
    unfold sc
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, xD, xo, eta]; linarith [hβ.1])
  have hR3 : sc (xT + xD) N ^ 3 = sc (3 * (xT + xD)) N := by
    unfold sc
    rw [← Real.rpow_mul_natCast hn.le]
    congr 1
    push_cast
    ring
  have hL2 : L = L' ^ 2 := by dsimp [L, L', m]; rw [Nat.mul_comm 2 P.mc, pow_mul]
  have hE : E = A * L * X + B * L' * Y := by
    dsimp only [E, A, B, X, Y, L', Pm.Lc]
    rw [hL2, hR3]
    dsimp only [L']
    ring
  have hE' : E ≤ A * L * X + B * L * Y := by
    rw [hE]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL' hB) hY0)
  constructor
  · calc
      _ ≤ A * L * sc (-613602 * eta) N + B * L * sc (-651901 * eta) N :=
        hE'.trans (add_le_add (mul_le_mul_of_nonneg_left hX (mul_nonneg hA hL0))
          (mul_le_mul_of_nonneg_left hY (mul_nonneg hB hL0)))
      _ ≤ (1 / 2) * sc (-(3 / 5)) N + (1 / 2) * sc (-(3 / 5)) N :=
        add_le_add (h₁ N (by omega) hN) (h₂ N (by omega) hN)
      _ = _ := by ring
  · calc
      _ ≤ C * L * X + C * L * Y := hE'.trans (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hL0) hX0)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hL0) hY0))
      _ = C * (L * (X + Y)) := by ring

#print axioms lngB_occ_loss

end ChaosF.Proofs
