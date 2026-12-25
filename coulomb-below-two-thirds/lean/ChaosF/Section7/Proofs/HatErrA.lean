module

public import ChaosF.Section7.RestartDefs

/-! # hat_error pieces (see hatbrief) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6

/-- The scaled offset of the physical mark at `b₁` from the Vlasov path issued from `Z(a)_i` at `a`. -/
noncomputable def hteE {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (i : Fin N) : Phase :=
  (L.I.h⁻¹ • ((Z L.I.b i).1 - (F.path L.I.a (Z L.I.a) i L.I.b).1), (Z L.I.b i).2 - (F.path L.I.a (Z L.I.a) i L.I.b).2)

/-- The near sum of the step error, with threshold `Lm` in place of `Λ₂`. -/
noncomputable def hteNear {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : ℝ → Config N) (S₀ : Finset (Fin N)) (Lm : ℝ) (i : Fin N) : ℝ :=
  ∑ l ∈ (S₀.erase i).filter (fun l => L.I.pr F.E back (Z (L.I.from' back) i) (Z (L.I.from' back) l) ≤ Lm * rr L),
    bn F L back (Z (L.I.from' back)) S₀ i l

/-- Scalar comparison for the radial cut: `0 ≤ b - a` and `(b - a) ν_y ≤ ν_x - ν_y` for `a, b` the two caps. -/
theorem hte_scal (t nx ny : ℝ) (ht : 0 ≤ t) (hny : 0 < ny) (hxy : ny ≤ nx) :
    0 ≤ min 1 (t / ny) - min 1 (t / nx) ∧ (min 1 (t / ny) - min 1 (t / nx)) * ny ≤ nx - ny := by
  have hnx : 0 < nx := lt_of_lt_of_le hny hxy
  rcases le_total ny t with h | h
  · have hb : min 1 (t / ny) = 1 := min_eq_left (by rw [le_div_iff₀ hny]; linarith)
    rcases le_total nx t with h2 | h2
    · have ha : min 1 (t / nx) = 1 := min_eq_left (by rw [le_div_iff₀ hnx]; linarith)
      rw [hb, ha]
      constructor
      · norm_num
      · nlinarith
    · have hq1 : t / nx ≤ 1 := (div_le_one hnx).mpr h2
      have ha : min 1 (t / nx) = t / nx := min_eq_right hq1
      rw [hb, ha]
      have hq : t / nx * nx = t := div_mul_cancel₀ t hnx.ne'
      have hq0 : 0 ≤ t / nx := div_nonneg ht hnx.le
      constructor
      · linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 (show ny ≤ t / nx * nx by linarith)) hny.le,
          mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 hxy), sq_nonneg (nx - ny), mul_pos hnx hny]
  · have hb : min 1 (t / ny) = t / ny := min_eq_right ((div_le_one hny).mpr h)
    have hq1 : t / nx ≤ 1 := (div_le_one hnx).mpr (le_trans h hxy)
    have ha : min 1 (t / nx) = t / nx := min_eq_right hq1
    have hmono : t / nx ≤ t / ny := div_le_div_of_nonneg_left ht hny hxy
    rw [hb, ha]
    have hq : t / nx * nx = t := div_mul_cancel₀ t hnx.ne'
    have hp : t / ny * ny = t := div_mul_cancel₀ t hny.ne'
    constructor
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hq1) (sub_nonneg.2 hxy)]

/-- The lipschitz bound when `‖y‖ ≤ ‖x‖`. -/
theorem hte_rproj_aux (t : ℝ) (ht : 0 ≤ t) (x y : Phase) (hxy : ‖y‖ ≤ ‖x‖) :
    ‖rproj t x - rproj t y‖ ≤ 2 * ‖x - y‖ := by
  unfold rproj
  have ha0 : 0 ≤ min 1 (t / ‖x‖) := le_min zero_le_one (div_nonneg ht (norm_nonneg _))
  have ha1 : min 1 (t / ‖x‖) ≤ 1 := min_le_left _ _
  have e : min 1 (t / ‖x‖) • x - min 1 (t / ‖y‖) • y =
      min 1 (t / ‖x‖) • (x - y) + (min 1 (t / ‖x‖) - min 1 (t / ‖y‖)) • y := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖min 1 (t / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
    exact mul_le_of_le_one_left (norm_nonneg _) ha1
  have h2 : ‖(min 1 (t / ‖x‖) - min 1 (t / ‖y‖)) • y‖ ≤ ‖x‖ - ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hpos
    · rw [← h0, mul_zero]
      linarith [norm_nonneg x]
    · obtain ⟨hab, hsc⟩ := hte_scal t ‖x‖ ‖y‖ ht hpos hxy
      rw [abs_sub_comm, abs_of_nonneg hab]
      exact hsc
  have h3 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
  rw [e]
  calc ‖min 1 (t / ‖x‖) • (x - y) + (min 1 (t / ‖x‖) - min 1 (t / ‖y‖)) • y‖
      ≤ ‖min 1 (t / ‖x‖) • (x - y)‖ + ‖(min 1 (t / ‖x‖) - min 1 (t / ‖y‖)) • y‖ := norm_add_le _ _
    _ ≤ 2 * ‖x - y‖ := by linarith

/-- Radial projection: the constant of the text (1) is replaced by 2 for the product norm on `Phase`. -/
theorem hte_rproj_lip (t : ℝ) (ht : 0 ≤ t) (x y : Phase) : ‖rproj t x - rproj t y‖ ≤ 2 * ‖x - y‖ := by
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact hte_rproj_aux t ht x y h
  · have := hte_rproj_aux t ht y x h
    rw [norm_sub_rev (rproj t y), norm_sub_rev y x] at *
    linarith

theorem hte_rproj_self (t : ℝ) (ht : 0 ≤ t) (x : Phase) : ‖x - rproj t x‖ = max 0 (‖x‖ - t) := by
  unfold rproj
  rcases eq_or_ne x 0 with hx | hx
  · subst hx
    simp only [smul_zero, sub_zero, norm_zero, zero_sub]
    rw [max_eq_left (show -t ≤ 0 by linarith)]
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have e : x - min 1 (t / ‖x‖) • x = (1 - min 1 (t / ‖x‖)) • x := by rw [sub_smul, one_smul]
    rw [e, norm_smul, Real.norm_eq_abs]
    rcases le_total ‖x‖ t with h | h
    · have h1 : 1 ≤ t / ‖x‖ := (one_le_div hn).mpr h
      rw [min_eq_left h1, sub_self, abs_zero, zero_mul]
      rw [max_eq_left (show ‖x‖ - t ≤ 0 by linarith)]
    · have h1 : t / ‖x‖ ≤ 1 := (div_le_one hn).mpr h
      rw [min_eq_right h1, abs_of_nonneg (sub_nonneg.mpr h1), max_eq_right (show (0:ℝ) ≤ ‖x‖ - t by linarith)]
      rw [sub_mul, div_mul_cancel₀ t hn.ne', one_mul]

theorem hte_rproj_sub (t : ℝ) (ht : 0 ≤ t) (x y : Phase) : ‖x - rproj t y‖ ≤ 2 * ‖x - y‖ + max 0 (‖x‖ - t) := by
  have h1 : ‖x - rproj t y‖ ≤ ‖x - rproj t x‖ + ‖rproj t x - rproj t y‖ := by
    have := norm_add_le (x - rproj t x) (rproj t x - rproj t y)
    simpa using this
  rw [hte_rproj_self t ht x] at h1
  linarith [hte_rproj_lip t ht x y]

theorem hte_T0_nonneg {N : ℕ} (L : Restart N) : 0 ≤ T0 L := by
  unfold T0 scGam powScale
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.sqrt_nonneg _)

