module

public import RieszChaos.Soft.Setup

/-! # Scalar lemmas for the family theorem (prefix `sdfam_`)

* `sdfam_log_bound`: `d^{1/8} (1 + log(1/d)) ≤ 17 d^{1/16}` for `0 < d ≤ 1`.
* `sdfam_cut_le_one`: `0 < d_N ≤ 1` for `N ≥ 1`.
* `sdfam_cut_tendsto`, `sdfam_cut16_tendsto`: `d_N → 0` and `d_N^{1/16} → 0`. -/

@[expose] public section

open Filter Topology

namespace RieszChaos.ProofsB

lemma sdfam_log_bound {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1) :
    d ^ ((1 : ℝ) / 8) * (1 + Real.log (1 / d)) ≤ 17 * d ^ ((1 : ℝ) / 16) := by
  set q : ℝ := d ^ ((1 : ℝ) / 16) with hqdef
  have hq0 : 0 < q := Real.rpow_pos_of_pos hd0 _
  have hq1 : q ≤ 1 := Real.rpow_le_one hd0.le hd1 (by norm_num)
  have hqd : q ^ (16 : ℕ) = d := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    norm_num
  have hd8 : d ^ ((1 : ℝ) / 8) = q ^ 2 := by
    rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    norm_num
  have hlog : Real.log (1 / d) = 16 * Real.log (1 / q) := by
    rw [← hqd, one_div, one_div, ← inv_pow, Real.log_pow]
    push_cast
    ring
  have hL : Real.log (1 / q) ≤ 1 / q := by
    have := Real.log_le_sub_one_of_pos (one_div_pos.2 hq0)
    have h2 : (0 : ℝ) ≤ 1 / q := by positivity
    linarith
  have hL16 : Real.log (1 / d) ≤ 16 * (1 / q) := by
    rw [hlog]
    linarith
  rw [hd8]
  have hq2 : q ^ 2 * (16 * (1 / q)) = 16 * q := by
    field_simp
  have hpos : 0 ≤ q ^ 2 := by positivity
  have hmul : q ^ 2 * Real.log (1 / d) ≤ q ^ 2 * (16 * (1 / q)) :=
    mul_le_mul_of_nonneg_left hL16 hpos
  have hqq : q ^ 2 ≤ q := by nlinarith
  nlinarith

lemma sdfam_cut_le_one {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    0 < softCutoffScale σ N ∧ softCutoffScale σ N ≤ 1 := by
  refine ⟨softCutoffScale_pos (by omega), ?_⟩
  unfold softCutoffScale
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)

lemma sdfam_cut_tendsto {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun N : ℕ => softCutoffScale σ N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-σ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hσ
  exact h1.comp tendsto_natCast_atTop_atTop

lemma sdfam_cut16_tendsto {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun N : ℕ => softCutoffScale σ N ^ ((1 : ℝ) / 16)) atTop (𝓝 0) := by
  have h := (sdfam_cut_tendsto hσ).rpow (tendsto_const_nhds (x := (1 : ℝ) / 16))
    (Or.inr (by norm_num))
  simpa [Real.zero_rpow] using h

end RieszChaos.ProofsB
