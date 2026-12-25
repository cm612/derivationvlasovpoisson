module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Combining the scaled contributions to propagation -/

@[expose] public section

namespace ChaosF.Proofs

theorem pth_prop_gain {l s τ C R t X Y Z B E M A J D I H : ℝ}
    (hl : 0 ≤ l) (hls : l ≤ s) (hlt : l ≤ τ) (htau : 0 < τ) (hc : 0 ≤ C) (hr : 1 ≤ R)
    (ht : 0 ≤ t) (hx : l * X ≤ t) (hy : l * Y ≤ 3 * t) (hz : l * Z ≤ t)
    (hb : l * B ≤ 2 * t) (he : E ≤ R * X) (hm : M ≤ R * Y + t / τ)
    (ha : A ≤ R * X) (hj : J ≤ R * Z) (hd : D ≤ R * B)
    (hi : 0 ≤ I) (hh : 0 ≤ H) (hsi : s * I ≤ t) (hth : τ * H ≤ t) :
    2 * l * (C * (E + M + A + J + 2 * D + R * I + H)) ≤ 26 * C * R * t := by
  have hR := zero_le_one.trans hr
  have htR : t ≤ R * t := le_mul_of_one_le_left ht hr
  have transfer {U V c : ℝ} (huv : U ≤ R * V) (hvt : l * V ≤ c * t) : l * U ≤ c * (R * t) :=
    calc
      _ ≤ l * (R * V) := mul_le_mul_of_nonneg_left huv hl
      _ = R * (l * V) := by ring
      _ ≤ R * (c * t) := mul_le_mul_of_nonneg_left hvt hR
      _ = _ := by ring
  have hE : l * E ≤ R * t := by simpa only [one_mul] using transfer he (c := 1) (by simpa using hx)
  have hA : l * A ≤ R * t := by simpa only [one_mul] using transfer ha (c := 1) (by simpa using hx)
  have hJ : l * J ≤ R * t := by simpa only [one_mul] using transfer hj (c := 1) (by simpa using hz)
  have hD : l * D ≤ 2 * (R * t) := transfer hd hb
  have hY : l * (R * Y) ≤ 3 * (R * t) := transfer le_rfl hy
  have hfrac : l * (t / τ) ≤ t := by
    rw [← mul_div_assoc, div_le_iff₀ htau]
    exact (mul_le_mul_of_nonneg_right hlt ht).trans_eq (mul_comm _ _)
  have hM : l * M ≤ 4 * (R * t) := by
    have h := mul_le_mul_of_nonneg_left hm hl
    rw [mul_add] at h
    linarith only [h, hY, hfrac, htR]
  have hI : l * (R * I) ≤ R * t := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hls hi).trans hsi) hR
  have hH : l * H ≤ R * t := ((mul_le_mul_of_nonneg_right hlt hh).trans hth).trans htR
  calc
    _ = (2 * C) * (l * E + l * M + l * A + l * J + 2 * (l * D) + l * (R * I) + l * H) := by ring
    _ ≤ (2 * C) * (13 * (R * t)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hE, hM, hA, hJ, hD, hI, hH])
        (mul_nonneg (by norm_num) hc)
    _ = _ := by ring

end ChaosF.Proofs
