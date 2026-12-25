module

public import ChaosF.Section9.Proofs.LngCTargetFirstSlab

/-! # Separation and mass of first-level target tubes -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eW)
open S9 Set

theorem lngC_target_first_width {N : ℕ} (hN : 2 ≤ N) {P : Pm}
    (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000000) {x U z : ℝ} (hx : x ∈ Icc xe xD)
    (hU : sc (xVs x - 1 / 100000) N ≤ U)
    (hz : min 1 U = sc (z - lngC_M1 x) N) (hw : logScale N ^ 4 * sc eW N ≤ U)
    (hlen : lngC_slabLen N z U * U = sc (xT - lngC_M1 x) N) :
    let V := sc (P.κ / 400) N * U
    let B := sc (P.κ / 400) N * max (lngC_width N z U) (sc (xT + x) N)
    B / V ≤ sc (-2 * P.κ) N * sc (xT + x - xD) N ∧
      lngC_slabLen N z U * V * B ^ 2 ≤ sc (3 * xT + 2 * (xf + 1 / 1000)) N := by
  intro V B
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hp := zero_lt_one.trans hn
  have pos (a : ℝ) : 0 < sc a N := Real.rpow_pos_of_pos hp _
  let u := xVs x - 1 / 100000
  let d := xT - 4 * z / 3 + eW
  let j := xT + x
  let k := P.κ / 400
  let s := -2 * P.κ + (xT + x - xD)
  let m := 3 * xT + 2 * (xf + 1 / 1000)
  have hU₀ : 0 < U := (pos u).trans_le hU
  have hneg : u ≤ 0 := by
    have h₁ := hx.1
    have h₂ := hx.2
    unfold u xVs lev xe xD eta at *
    norm_num at *
    linarith
  have hzl : u + lngC_M1 x ≤ z := by
    apply (add_le_add_iff_right (-lngC_M1 x)).mp
    suffices u ≤ z - lngC_M1 x by linarith
    apply (Real.rpow_le_rpow_left_iff hn).mp
    change sc u N ≤ sc (z - lngC_M1 x) N
    rw [← hz]
    exact le_min (Real.rpow_le_one_of_one_le_of_nonpos hn.le hneg) hU
  have hwidth : lngC_width N z U = sc d N := by
    unfold lngC_width d
    rw [ite_eq_left hw]
  have hcalc :
      d ≤ s + u ∧ j ≤ s + u ∧
        xT - lngC_M1 x + 3 * k + 2 * d ≤ m ∧
        xT - lngC_M1 x + 3 * k + 2 * j ≤ m := by
    have hxe := hx.1
    have hxd := hx.2
    have hκ₂ := hκ.2
    unfold d s u j k m at *
    unfold lngC_M1 xVs lev xT xe xD xf eW eta at *
    norm_num at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  let W := max (sc d N) (sc j N)
  change B / V ≤ _ ∧ _
  have hB : B = sc k N * W := by unfold B W k j; rw [hwidth]
  constructor
  · rw [hB]
    unfold V
    change (sc k N * W) / (sc k N * U) ≤ _
    rw [mul_div_mul_left _ _ (pos k).ne']
    have hW : W ≤ sc (s + u) N := max_le
      (Real.rpow_le_rpow_of_exponent_le hn.le hcalc.1)
      (Real.rpow_le_rpow_of_exponent_le hn.le hcalc.2.1)
    calc
      _ ≤ sc (s + u) N / U := div_le_div_of_nonneg_right hW hU₀.le
      _ = sc s N * (sc u N / U) := by
        rw [show sc (s + u) N = sc s N * sc u N from Real.rpow_add hp _ _, mul_div_assoc]
      _ ≤ sc s N := mul_le_of_le_one_right (pos s).le ((div_le_one hU₀).mpr hU)
      _ = _ := Real.rpow_add hp _ _
  · rw [hB]
    have hmass (a : ℝ) (ha : W = sc a N) (hexp : xT - lngC_M1 x + 3 * k + 2 * a ≤ m) :
        lngC_slabLen N z U * V * (sc k N * W) ^ 2 ≤ sc m N := by
      calc
        _ = (lngC_slabLen N z U * U) * (sc k N ^ 3 * sc a N ^ 2) := by
          rw [ha]
          unfold V k
          ring
        _ ≤ _ := by
          rw [hlen]
          unfold sc
          simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
          apply Real.rpow_le_rpow_of_exponent_le hn.le
          push_cast
          linarith only [hexp]
    rcases le_total (sc d N) (sc j N) with hle | hle
    · exact hmass j (max_eq_right hle) hcalc.2.2.2
    · exact hmass d (max_eq_left hle) hcalc.2.2.1

end ChaosF.Proofs
