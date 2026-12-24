module

public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section3.Proofs.SparseCells

/-! The lengths and unexpanded radii of the long-interval slabs (L10520–10686). -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eW)
open S9 (xT xD xr xb lp_absorb lp_sc_pos)

private lemma lngC_one_le {N : ℕ} (hN : 2 ≤ N) : (1 : ℝ) ≤ N := by
  exact_mod_cast (show 1 ≤ N by omega)

private lemma lngC_pos {N : ℕ} (hN : 2 ≤ N) (e : ℝ) : 0 < sc e N :=
  lp_sc_pos (by exact_mod_cast hN) e

private lemma lngC_sc_le {N : ℕ} (hN : 2 ≤ N) {e f : ℝ} (h : e ≤ f) :
    sc e N ≤ sc f N :=
  Real.rpow_le_rpow_of_exponent_le (lngC_one_le hN) h

private lemma lngC_sc_add {N : ℕ} (hN : 2 ≤ N) (e f : ℝ) :
    sc (e + f) N = sc e N * sc f N := by
  have hNr : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one (lngC_one_le hN)
  exact Real.rpow_add hNr e f

/-- The slab duration at a speed `U` for a given `z`. -/
noncomputable def lngC_slabLen (N : ℕ) (z U : ℝ) : ℝ :=
  sc (xT - z) N / max 1 U

/-- The prescribed width before multiplication by `P.Lv N`. -/
noncomputable def lngC_width (N : ℕ) (z U : ℝ) : ℝ :=
  if logScale N ^ 4 * sc eW N ≤ U then sc (xT - 4 * z / 3 + eW) N
  else sc (xT - z) N * U / max 1 U

lemma lngC_slabLen_pos {N : ℕ} (hN : 2 ≤ N) (z U : ℝ) :
    0 < lngC_slabLen N z U :=
  div_pos (lngC_pos hN _) (lt_of_lt_of_le zero_lt_one (le_max_left 1 U))

lemma lngC_slabLen_le {N : ℕ} (hN : 2 ≤ N) (z U : ℝ) :
    lngC_slabLen N z U ≤ sc (-z) N * sc xT N := by
  unfold lngC_slabLen
  have hmax : 0 < max (1 : ℝ) U := lt_of_lt_of_le zero_lt_one (le_max_left 1 U)
  calc
    _ ≤ sc (xT - z) N := (div_le_iff₀ hmax).2
      (le_mul_of_one_le_right (lngC_pos hN _).le (le_max_left 1 U))
    _ = sc (-z) N * sc xT N := by rw [show xT - z = -z + xT by ring, lngC_sc_add hN]

private lemma lngC_speedFloor : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    sc (xr - 1 / 250) N ≤ sc xr N / 4 := by
  obtain ⟨N₀, hN₀⟩ := lp_absorb 4 (1 / 250) (by norm_num)
  refine ⟨N₀, fun N hlarge hN => ?_⟩
  have h4 : 4 ≤ sc (1 / 250) N := hN₀ N hlarge
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
  calc
    sc (xr - 1 / 250) N * 4 ≤ sc (xr - 1 / 250) N * sc (1 / 250) N :=
      mul_le_mul_of_nonneg_left h4 (lngC_pos hN _).le
    _ = sc xr N := by
      rw [← lngC_sc_add hN, show xr - 1 / 250 + 1 / 250 = xr by ring]

/-- The smallest speed bin already exceeds the nominal horizon by a fixed power. -/
theorem lngC_speed : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ U : ℝ, sc xr N / 4 ≤ U → sc (7 / 100) N * sc xT N ≤ U := by
  obtain ⟨N₀, hN₀⟩ := lngC_speedFloor
  refine ⟨N₀, fun N hlarge hN U hU => ?_⟩
  rw [← lngC_sc_add hN]
  exact (lngC_sc_le hN (show 7 / 100 + xT ≤ xr - 1 / 250 by
    norm_num [xT, xr, eta])).trans ((hN₀ N hlarge hN).trans hU)

/-- The cutoff radius is smaller by a fixed power in both slab constructions. -/
theorem lngC_radius : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ z U : ℝ, z ≤ 261 / 1000 + xD → sc xr N / 4 ≤ U →
      sc (1 / 50) N * sc xb N ≤ sc (xT - 4 * z / 3 + eW) N ∧
      sc (1 / 50) N * sc xb N ≤ sc (xT - z) N * U / max 1 U := by
  obtain ⟨N₀, hN₀⟩ := lngC_speedFloor
  refine ⟨N₀, fun N hlarge hN z U hz hU => ?_⟩
  rw [← lngC_sc_add hN]
  constructor
  · apply lngC_sc_le hN
    norm_num [xT, xD, xb, eW, eta] at hz ⊢
    linarith
  · have hfloor : sc (xr - 1 / 250) N ≤ U := (hN₀ N hlarge hN).trans hU
    have hfloor_one : sc (xr - 1 / 250) N ≤ 1 := by
      have h := lngC_sc_le hN (show xr - 1 / 250 ≤ 0 by norm_num [xr, eta])
      simpa only [sc, Real.rpow_zero] using h
    have hleft : sc (1 / 50 + xb) N ≤ sc (xT - z + (xr - 1 / 250)) N := by
      apply lngC_sc_le hN
      norm_num [xT, xD, xr, xb, eta] at hz ⊢
      linarith
    rw [lngC_sc_add hN (xT - z) (xr - 1 / 250)] at hleft
    refine hleft.trans ?_
    by_cases hu : U ≤ 1
    · rw [max_eq_left hu, div_one]
      exact mul_le_mul_of_nonneg_left hfloor (lngC_pos hN _).le
    · have hu₁ : 1 ≤ U := le_of_lt (lt_of_not_ge hu)
      rw [max_eq_right hu₁, mul_div_cancel_right₀ _ (ne_of_gt (zero_lt_one.trans_le hu₁))]
      exact mul_le_of_le_one_right (lngC_pos hN _).le hfloor_one

/-- At low speed, the unexpanded width is exactly the slab duration times the speed. -/
lemma lngC_mesh_unrefined {N : ℕ} {z U : ℝ} (hU : U ≠ 0) :
    (sc (xT - z) N * U / max 1 U) / U = lngC_slabLen N z U := by
  unfold lngC_slabLen
  rw [mul_comm (sc (xT - z) N) U, mul_div_assoc, mul_div_cancel_left₀ _ hU]

/-- The refined width divided by speed is smaller than the slab duration by a positive
power depending only on the lower endpoint for `z`. The high-speed threshold implies
`sc eW N ≤ U`, which suffices here. -/
theorem lngC_mesh {N : ℕ} (hN : 2 ≤ N) {z₀ z U : ℝ} (hz₀ : 0 < z₀)
    (hz : z₀ ≤ z) (hU : sc eW N ≤ U) :
    let δ := min (z₀ / 3) (1 / 100)
    0 < δ ∧ sc δ N * (sc (xT - 4 * z / 3 + eW) N / U) ≤ lngC_slabLen N z U := by
  let δ : ℝ := min (z₀ / 3) (1 / 100)
  change 0 < δ ∧ sc δ N * (sc (xT - 4 * z / 3 + eW) N / U) ≤ lngC_slabLen N z U
  have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδz : δ ≤ z₀ / 3 := min_le_left _ _
  have hzpos : 0 < z := hz₀.trans_le hz
  have hUpos : 0 < U := (lngC_pos hN _).trans_le hU
  refine ⟨hδpos, ?_⟩
  rw [← mul_div_assoc, ← lngC_sc_add hN]
  unfold lngC_slabLen
  by_cases hU₁ : U ≤ 1
  · rw [max_eq_left hU₁, div_one]
    apply (div_le_iff₀ hUpos).2
    calc
      _ ≤ sc ((xT - z) + eW) N := lngC_sc_le hN (by linarith)
      _ = sc (xT - z) N * sc eW N := lngC_sc_add hN _ _
      _ ≤ sc (xT - z) N * U := mul_le_mul_of_nonneg_left hU (lngC_pos hN _).le
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hU₁))]
    apply div_le_div_of_nonneg_right _ hUpos.le
    apply lngC_sc_le hN
    have heW : eW < 0 := by norm_num [eW, eta]
    linarith

/-- The unexpanded width satisfies the mesh condition in each speed range. -/
lemma lngC_width_mesh {N : ℕ} (hN : 2 ≤ N) {z U : ℝ} (hz : 0 < z) (hU : 0 < U) :
    lngC_width N z U / U ≤ lngC_slabLen N z U := by
  unfold lngC_width
  split_ifs with hfast
  · have hW : sc eW N ≤ U :=
      (le_mul_of_one_le_left (lngC_pos hN eW).le (one_le_pow₀ (st_logScale_one hN))).trans hfast
    obtain ⟨hδ, hgap⟩ := lngC_mesh hN hz le_rfl hW
    have hd : (1 : ℝ) ≤ sc (min (z / 3) (1 / 100)) N := by
      simpa only [sc, Real.rpow_zero] using lngC_sc_le hN hδ.le
    exact (le_mul_of_one_le_left (div_nonneg (lngC_pos hN _).le hU.le) hd).trans hgap
  · exact (lngC_mesh_unrefined hU.ne').le

/-- The prescribed width stays below the square of the speed with the power gap
from the nominal horizon. -/
lemma lngC_width_square {N : ℕ} (hN : 2 ≤ N) {z U : ℝ} (hz : 0 < z) (hU : 0 < U)
    (hfast : sc (7 / 100) N * sc xT N ≤ U) :
    sc (7 / 100) N * lngC_width N z U ≤ U ^ 2 := by
  have hmesh := (div_le_iff₀ hU).1 (lngC_width_mesh hN hz hU)
  have hzle : sc (-z) N ≤ 1 := by
    simpa only [sc, Real.rpow_zero] using lngC_sc_le hN (neg_nonpos.mpr hz.le)
  have hlen : lngC_slabLen N z U ≤ sc xT N :=
    (lngC_slabLen_le hN z U).trans (mul_le_of_le_one_left (lngC_pos hN _).le hzle)
  calc
    _ ≤ sc (7 / 100) N * (lngC_slabLen N z U * U) :=
      mul_le_mul_of_nonneg_left hmesh (lngC_pos hN _).le
    _ ≤ (sc (7 / 100) N * sc xT N) * U := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlen (lngC_pos hN _).le) hU.le
    _ ≤ U ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hfast hU.le

end ChaosF.Proofs
