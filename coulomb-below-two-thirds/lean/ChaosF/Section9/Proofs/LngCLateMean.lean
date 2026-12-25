module

public import ChaosF.Section9.Proofs.LngCLateSlab

/-! # Mean cost for a fast predecessor at the dagger scale -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (sc eW)
open S9 Set

theorem lngC_late_mean {N : ℕ} (hN : 2 ≤ N) {P : Pm}
    (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000000) {U z : ℝ} (hU : 0 < U)
    (hz : min 1 U = sc (z - lngC_M1 xDd) N) (hz' : z ≤ lngC_M1 xDd)
    (hw : logScale N ^ 4 * sc eW N ≤ U)
    (hlen : lngC_slabLen N z U * U = sc (xT - lngC_M1 xDd) N) :
    let V := sc (P.κ / 400) N * U
    let B := sc (P.κ / 400) N * max (lngC_width N z U) (sc (xT + xDd) N)
    lngC_slabLen N z U * B ^ 2 * V * min 1 (V ^ 3) ≤ sc (75/1000 - 1) N := by
  intro V B
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp := zero_lt_one.trans hn
  have pos (a : ℝ) : 0 < sc a N := Real.rpow_pos_of_pos hp _
  let k := P.κ / 400
  let d := xT - 4 * z / 3 + eW
  let j := xT + xDd
  have hwidth : lngC_width N z U = sc d N := by
    unfold lngC_width d
    rw [ite_eq_left hw]
  have hmin : min 1 (V ^ 3) ≤ (sc k N * sc (z - lngC_M1 xDd) N) ^ 3 := by
    rw [← hz]
    rcases le_total 1 U with h | h
    · rw [min_eq_left h,mul_one]
      exact (min_le_left _ _).trans (one_le_pow₀ (Real.one_le_rpow hn.le (by unfold k; linarith [hκ.1])))
    · rw [min_eq_right h]
      exact min_le_right _ _
  have hl : 0 ≤ lngC_slabLen N z U := (lngC_slabLen_pos hN z U).le
  have hv : 0 < V := mul_pos (pos _) hU
  apply (mul_le_mul_of_nonneg_left hmin (mul_nonneg (mul_nonneg hl (sq_nonneg B)) hv.le)).trans
  have hcalc : ∀ a : ℝ, a = d ∨ a = j →
      xT - lngC_M1 xDd + 6 * k + 2 * a + 3 * (z - lngC_M1 xDd) ≤ 75 / 1000 - 1 := by
    rintro a (rfl | rfl) <;> dsimp only [d,j,k,lngC_M1,xT,xDd,eW,eta] at * <;> linarith [hκ.2]
  obtain ⟨a,ha,hB⟩ : ∃ a : ℝ, (a = d ∨ a = j) ∧ B = sc k N * sc a N := by
    unfold B
    rw [hwidth]
    rcases le_total (sc d N) (sc j N) with h | h
    · exact ⟨j,Or.inr rfl,congrArg _ (max_eq_right h)⟩
    · exact ⟨d,Or.inl rfl,congrArg _ (max_eq_left h)⟩
  calc
    _ = (lngC_slabLen N z U * U) * sc k N ^ 6 * sc a N ^ 2 * sc (z - lngC_M1 xDd) N ^ 3 := by
      rw [hB]
      unfold V k
      ring
    _ ≤ _ := by
      rw [hlen]
      unfold sc
      simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le hn.le
      push_cast
      linarith only [hcalc a ha]

end ChaosF.Proofs
