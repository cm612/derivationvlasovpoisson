module

public import ChaosF.Section3.Proofs.GtMassBox

/-! Volume of the intersection of a position ball with a straight flight tube. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal BigOperators

/-- Along a straight flight, a ball of radius `R` cuts out at most order `R / r` balls of radius `r`. -/
lemma lngC_launch_fibre (z v c : Pos) (H r R : ℝ) (_hH : 0 ≤ H) (hr : 0 < r) (hR : r ≤ R) :
    volume {x : Pos | ‖x - c‖ ≤ R ∧ ∃ u ∈ Icc 0 (2 * H), ‖x - (z + u • v)‖ ≤ r} ≤
      ENNReal.ofReal (1000 * sp_C0 * R * r ^ 2) := by
  let A := {x : Pos | ‖x - c‖ ≤ R ∧ ∃ u ∈ Icc 0 (2 * H), ‖x - (z + u • v)‖ ≤ r}
  have hR₀ : 0 ≤ R := hr.le.trans hR
  by_cases hv : v = 0
  · have hsub : A ⊆ Metric.closedBall z r := by
      rintro x ⟨_, u, _, hu⟩
      simpa only [Metric.mem_closedBall, dist_eq_norm, hv, smul_zero, add_zero] using hu
    refine (measure_mono hsub).trans ?_
    rw [gm_vol_ball _ _ hr.le]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_right hR (mul_nonneg sp_C0_nonneg (sq_nonneg r))
    have hpos : 0 ≤ sp_C0 * R * r ^ 2 := by positivity [sp_C0_nonneg]
    nlinarith only [h, hpos]
  rcases A.eq_empty_or_nonempty with hA | ⟨x₀, hx₀, u₀, _, hu₀⟩
  · change volume A ≤ _
    simp [hA]
  have hV : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let k := ⌊8 * R / r⌋₊ + 1
  let node (j : Fin k) := u₀ + ((j : ℝ) * r - 4 * R) / ‖v‖
  let balls (j : Fin k) := Metric.closedBall (z + node j • v) (2 * r)
  have hdist (a b : ℝ) : ‖(z + a • v) - (z + b • v)‖ = |a - b| * ‖v‖ := by
    rw [show (z + a • v) - (z + b • v) = (a - b) • v by rw [sub_smul]; abel,
      norm_smul, Real.norm_eq_abs]
  have hcover : A ⊆ ⋃ j, balls j := by
    rintro x ⟨hx, u, _, hu⟩
    have ha := norm_sub_le_norm_sub_add_norm_sub (z + u • v) x (z + u₀ • v)
    rw [norm_sub_rev (z + u • v) x, hdist] at ha
    have hb := norm_sub_le_norm_sub_add_norm_sub x x₀ (z + u₀ • v)
    have hc := norm_sub_le_norm_sub_add_norm_sub x c x₀
    rw [norm_sub_rev c x₀] at hc
    have hd : |u - u₀| * ‖v‖ ≤ 4 * R := by linarith only [ha, hb, hc, hx, hx₀, hu, hu₀, hR]
    have hd' : |(u - u₀) * ‖v‖| ≤ 4 * R := by rwa [abs_mul, abs_of_nonneg hV.le]
    let s := (u - u₀) * ‖v‖ + 4 * R
    obtain ⟨hlo, hhi⟩ := abs_le.mp hd'
    have hs₀ : 0 ≤ s := by dsimp [s]; linarith
    have hs₁ : s ≤ 8 * R := by dsimp [s]; linarith
    have hjk : ⌊s / r⌋₊ < k := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hs₁ hr.le))
    let j : Fin k := ⟨⌊s / r⌋₊, hjk⟩
    have hj₀ : (j : ℝ) * r ≤ s := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hs₀ hr.le))
    have hj₁ : s < ((j : ℝ) + 1) * r := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)
    have hnode : (u - node j) * ‖v‖ = s - (j : ℝ) * r := by
      dsimp only [node, s]
      field_simp [hV.ne']
      <;> ring
    have herr : ‖(z + u • v) - (z + node j • v)‖ ≤ r := by
      rw [hdist, ← show |(u - node j) * ‖v‖| = |u - node j| * ‖v‖ by
        rw [abs_mul, abs_of_nonneg hV.le], hnode, abs_of_nonneg (sub_nonneg.mpr hj₀)]
      linarith only [hj₁]
    refine mem_iUnion.mpr ⟨j, ?_⟩
    change x ∈ Metric.closedBall (z + node j • v) (2 * r)
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hu herr).trans_eq (two_mul r).symm)
  have hk : (k : ℝ) * r ≤ 9 * R := by
    have hf := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity : 0 ≤ 8 * R / r))
    dsimp only [k]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [hf, hR]
  change volume A ≤ _
  calc
    _ ≤ volume (⋃ j, balls j) := measure_mono hcover
    _ ≤ ∑ j, volume (balls j) := measure_iUnion_fintype_le volume balls
    _ = ENNReal.ofReal ((k : ℝ) * (sp_C0 * (2 * r) ^ 3)) := by
      simp only [balls, gm_vol_ball _ _ (by positivity : 0 ≤ 2 * r), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hm := mul_le_mul_of_nonneg_right hk (show 0 ≤ 8 * sp_C0 * r ^ 2 by positivity [sp_C0_nonneg])
      have hp : 0 ≤ sp_C0 * R * r ^ 2 := by positivity [sp_C0_nonneg]
      nlinarith only [hm, hp]

end ChaosF.Proofs
