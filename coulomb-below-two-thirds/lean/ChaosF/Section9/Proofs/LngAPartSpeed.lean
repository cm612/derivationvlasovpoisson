module

public import ChaosF.Section9.Proofs.LngCPartNum
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Discretization of the relative speed and partner level -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 Set

theorem lngA_part_speed {N : ℕ} (hN : 2≤N) (v : ℝ) (hv : 0 ≤ v) (G : Finset ℝ)
    (hg : ∀ y ∈ Icc 0 v, ∃ x ∈ G, y ≤ x ∧ x ≤ y+lngC_part_δ)
    (U : ℝ) (hlo : sc (-v-lngC_part_δ) N ≤ U) (hhi : U ≤ sc lngC_part_δ N) :
    ∃ x ∈ G, sc (-x-2*lngC_part_δ) N ≤ U ∧ U ≤ sc (-x+2*lngC_part_δ) N := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hu : 0 < U := (dps_sc_pos hN _).trans_le hlo
  let q := Real.logb N U
  have hq₀ : -v-lngC_part_δ ≤ q := (Real.le_logb_iff_rpow_le hn hu).mpr hlo
  have hq₁ : q ≤ lngC_part_δ := (Real.logb_le_iff_le_rpow hn hu).mpr hhi
  let y := min v (max 0 (-q))
  have hy : y ∈ Icc 0 v := ⟨le_min hv (le_max_left _ _), min_le_left _ _⟩
  have hy₀ : -q-lngC_part_δ ≤ y := by
    apply le_min
    · linarith only [hq₀]
    · exact (sub_le_self _ lngC_part_δ_pos.le).trans (le_max_right _ _)
  have hy₁ : y ≤ -q+lngC_part_δ := (min_le_right _ _).trans
    (max_le (by linarith only [hq₁]) (le_add_of_nonneg_right lngC_part_δ_pos.le))
  obtain ⟨x, hx, hx₀, hx₁⟩ := hg y hy
  refine ⟨x, hx, ?_, ?_⟩
  · exact (Real.le_logb_iff_rpow_le hn hu).mp (show -x-2*lngC_part_δ ≤ q by
      linarith only [hy₀, hx₀, lngC_part_δ_pos])
  · exact (Real.logb_le_iff_le_rpow hn hu).mp (show q ≤ -x+2*lngC_part_δ by
      linarith only [hy₁, hx₁])

theorem lngA_part_level {N : ℕ} (hN : 2 ≤ N) (hL : 0<logScale N)
    (hlog : logScale N ≤ sc (lngC_part_δ/2) N) (x y : ℝ)
    (_hx : x ∈ Icc xe xD) (hy : y ∈ Icc xe xD) (hxy : x ≤ y)
    (hyx : y ≤ x+lngC_part_δ) :
    lngC_part_a y ≤ -x ∧ lngC_part_b y ≤ -xDd ∧
      sc (xVp y - lngC_part_δ) N ≤ sc (xVp x) N / logScale N := by
  have ha := hy.2
  have hb := hy.1
  refine ⟨?_, ?_, ?_⟩
  · norm_num [lngC_part_a, lev, xD, xe, eta] at ha ⊢
    linarith
  · norm_num [lngC_part_b, lev, xD, xe, xDd, eta] at hb ⊢
    linarith
  · apply (le_div_iff₀ hL).mpr
    rw [mul_comm]
    apply lngC_part_absorb hN hlog
    norm_num [xVp, lev, xD, xe, eta, lngC_part_δ] at hyx ⊢
    linarith

end ChaosF.Proofs
