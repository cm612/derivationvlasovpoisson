module

public import ChaosF.Section3.Proofs.DpListN

/-! # Part F, Section 3: numerical side conditions of `dp_list` (prefix `dpn_`), part 2

The mesh `y/(4U) ≤ a`, the ratio `y/(4U) ≤ D2/8`, the bound `y ≤ 1`, and the bound `N^(-m) ≤ D2`
of the test parameters of `dp_list` (`dph_ok`, `dpl_core`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 Filter Topology

/-- The second part of the mesh, for any weight `w ≥ 0`. -/
lemma dpn_mesh_ii {Pf Pg Pξ b Hs U w : ℝ} (hPf0 : 0 < Pf) (hPg0 : 0 ≤ Pg) (hPξ0 : 0 ≤ Pξ) (hw : 0 ≤ w)
    (hU0 : 0 < U) (hG8 : 10 * (Pf * b) ≤ Hs * U) :
    40 * Pg * w * Pξ * b / (4 * U) ≤ Hs * (Pg * w * Pξ / Pf) := by
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * U)]
  have iden : Hs * (Pg * w * Pξ / Pf) * (4 * U) - 40 * Pg * w * Pξ * b
      = 4 * Pg * w * Pξ * (Hs * U - 10 * (Pf * b)) / Pf := by
    field_simp
    ring
  have hd : 0 ≤ Hs * U - 10 * (Pf * b) := by linarith
  have nn : 0 ≤ 4 * Pg * w * Pξ * (Hs * U - 10 * (Pf * b)) / Pf :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hPg0) hw) hPξ0) hd) hPf0.le
  linarith

/-- The mesh: `y/(4U) ≤ a` with `a = H_s min(1, P_g (min(1,U))⁻¹ P_ξ / P_f)`. -/
lemma dpn_mesh {Pf Pg Pξ b Hs U a y : ℝ}
    (hPf : 1 ≤ Pf) (hPg : 1 ≤ Pg) (hPξ : 1 ≤ Pξ) (hb : 0 ≤ b) (hHs : 0 ≤ Hs) (hU0 : 0 < U)
    (ha : a = Hs * min 1 (Pg * (min 1 U)⁻¹ * Pξ / Pf))
    (hy : y = 40 * Pg * max 1 U⁻¹ * Pξ * b)
    (hG7b : 10 * (Pg * Pξ * b) ≤ Hs) (hG7a : 10 * (Pg * Pξ * b) ≤ Hs * U ^ 2)
    (hG8 : 10 * (Pf * b) ≤ Hs * U) :
    y / (4 * U) ≤ a := by
  have h4U : 0 < 4 * U := by linarith
  have hPf0 : 0 < Pf := by linarith
  have hPg0 : 0 ≤ Pg := by linarith
  have hPξ0 : 0 ≤ Pξ := by linarith
  rw [ha, mul_min_of_nonneg _ _ hHs]
  refine le_min ?_ ?_
  · rcases le_total U 1 with h | h
    · have hw : max 1 U⁻¹ = U⁻¹ := max_eq_right (by rw [← one_div, le_div_iff₀ hU0]; linarith)
      rw [hy, hw, div_le_iff₀ h4U]
      have hi : U⁻¹ * U = 1 := inv_mul_cancel₀ hU0.ne'
      have key : 40 * Pg * U⁻¹ * Pξ * b * U = 40 * (Pg * Pξ * b) := by
        linear_combination (40 * Pg * Pξ * b) * hi
      have hk2 : 40 * Pg * U⁻¹ * Pξ * b * U ≤ 4 * (Hs * U) * U := by nlinarith
      have hk3 := le_of_mul_le_mul_right hk2 hU0
      nlinarith
    · have hm : min 1 U = 1 := min_eq_left h
      have hw : max 1 U⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ h)
      rw [hy, hw, div_le_iff₀ h4U]
      have hs1 : Hs * 1 ≤ Hs * U := mul_le_mul_of_nonneg_left h hHs
      nlinarith
  · rcases le_total U 1 with h | h
    · have hw : max 1 U⁻¹ = U⁻¹ := max_eq_right (by rw [← one_div, le_div_iff₀ hU0]; linarith)
      have hm : min 1 U = U := min_eq_right h
      rw [hy, hw, hm]
      exact dpn_mesh_ii hPf0 hPg0 hPξ0 (inv_nonneg.2 hU0.le) hU0 hG8
    · have hm : min 1 U = 1 := min_eq_left h
      have hw : max 1 U⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ h)
      rw [hy, hw, hm]
      have := dpn_mesh_ii hPf0 hPg0 hPξ0 zero_le_one hU0 hG8
      simpa using this

/-- The ratio `y/(4U) ≤ D2/8`, in the two cases `U ≥ 1` and `U < 1`. -/
lemma dpn_ratio {Pf Pg Pξ b Hs U y D2 : ℝ}
    (hPf : 1 ≤ Pf) (hPg : 1 ≤ Pg) (hPξ : 1 ≤ Pξ) (hb : 0 < b) (hHs : 0 < Hs) (hU0 : 0 < U)
    (hy : y = 40 * Pg * max 1 U⁻¹ * Pξ * b) (hD2 : D2 = Hs * Pg / (Pf ^ 2 * U ^ 3))
    (hA : 1 ≤ U → 80 * (Pf * (U ^ 2 * Pf * Pξ * b)) ≤ Hs)
    (hB : 80 * (Pf * Pf * Pξ * b) ≤ Hs) :
    y / (4 * U) ≤ D2 / 8 := by
  have hPf0 : 0 < Pf := by linarith
  have hPg0 : 0 ≤ Pg := by linarith
  have hPf0' : Pf ≠ 0 := hPf0.ne'
  have hU0' : U ≠ 0 := hU0.ne'
  have hi : U⁻¹ * U = 1 := inv_mul_cancel₀ hU0'
  have hD2' : D2 / 8 - y / (4 * U) = (Hs * Pg - 2 * y * (Pf ^ 2 * U ^ 2)) / (8 * (Pf ^ 2 * U ^ 3)) := by
    rw [hD2]
    field_simp
    ring
  have hnum : 0 ≤ Hs * Pg - 2 * y * (Pf ^ 2 * U ^ 2) := by
    rcases le_total U 1 with h | h
    · have hw : max 1 U⁻¹ = U⁻¹ := max_eq_right (by rw [← one_div, le_div_iff₀ hU0]; linarith)
      have hk : 2 * (40 * Pg * U⁻¹ * Pξ * b) * (Pf ^ 2 * U ^ 2)
          = Pg * (80 * (Pf * Pf * Pξ * b) * U) := by
        linear_combination (80 * Pg * Pξ * b * Pf ^ 2 * U) * hi
      have hU1 : 80 * (Pf * Pf * Pξ * b) * U ≤ 80 * (Pf * Pf * Pξ * b) := by
        have : 0 ≤ 80 * (Pf * Pf * Pξ * b) := by
          have : 0 ≤ b := hb.le
          positivity
        nlinarith
      have hk' : Pg * (80 * (Pf * Pf * Pξ * b) * U) ≤ Pg * Hs :=
        mul_le_mul_of_nonneg_left (le_trans hU1 hB) hPg0
      rw [hy, hw]
      nlinarith
    · have hw : max 1 U⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ h)
      have hA' := hA h
      have hk : 2 * (40 * Pg * 1 * Pξ * b) * (Pf ^ 2 * U ^ 2)
          = Pg * (80 * (Pf * (U ^ 2 * Pf * Pξ * b))) := by ring
      rw [hy, hw]
      nlinarith [mul_le_mul_of_nonneg_left hA' hPg0]
  have hq : 0 ≤ (Hs * Pg - 2 * y * (Pf ^ 2 * U ^ 2)) / (8 * (Pf ^ 2 * U ^ 3)) :=
    div_nonneg hnum (by positivity)
  linarith

/-- A level bound: `P · sc ed0 ≤ sc (eD EStar)` gives `P ≤ sc (EStar eP)`. -/
lemma dpn_lvl {N : ℕ} (hN : 2 ≤ N) {P : ℝ} (h : P * sc ed0 N ≤ sc (eD EStar) N) :
    P ≤ sc (EStar * eP) N := by
  have hN1 : 1 ≤ N := by omega
  have e : sc (eD EStar) N = sc ed0 N * sc (EStar * eP) N := by
    unfold eD; exact dps_sc_add hN1 ed0 (EStar * eP)
  rw [e] at h
  have h' : sc ed0 N * P ≤ sc ed0 N * sc (EStar * eP) N := by
    rw [mul_comm (sc ed0 N) P]; exact h
  exact le_of_mul_le_mul_left h' (dps_sc_pos hN _)

lemma dpn_two {N : ℕ} (hN : 2 ≤ N) {P₁ P₂ a b : ℝ} (h₁ : P₁ ≤ sc a N) (h₂ : P₂ ≤ sc b N)
    (h₁' : 0 ≤ P₁) (h₂' : 0 ≤ P₂) : P₁ * P₂ ≤ sc (a + b) N := by
  have hN1 : 1 ≤ N := by omega
  rw [← dpn_prod hN1]
  exact mul_le_mul h₁ h₂ h₂' ((dps_sc_pos hN _).le)

lemma dpn_three {N : ℕ} (hN : 2 ≤ N) {P₁ P₂ P₃ a b c : ℝ} (h₁ : P₁ ≤ sc a N) (h₂ : P₂ ≤ sc b N)
    (h₃ : P₃ ≤ sc c N) (h₁' : 0 ≤ P₁) (h₂' : 0 ≤ P₂) (h₃' : 0 ≤ P₃) :
    P₁ * P₂ * P₃ ≤ sc (a + b + c) N :=
  dpn_two hN (dpn_two hN h₁ h₂ h₁' h₂') h₃ (mul_nonneg h₁' h₂') h₃'

lemma dpn_four {N : ℕ} (hN : 2 ≤ N) {P₁ P₂ P₃ P₄ a b c d : ℝ} (h₁ : P₁ ≤ sc a N) (h₂ : P₂ ≤ sc b N)
    (h₃ : P₃ ≤ sc c N) (h₄ : P₄ ≤ sc d N) (h₁' : 0 ≤ P₁) (h₂' : 0 ≤ P₂) (h₃' : 0 ≤ P₃) (h₄' : 0 ≤ P₄) :
    P₁ * P₂ * P₃ * P₄ ≤ sc (a + b + c + d) N :=
  dpn_two hN (dpn_three hN h₁ h₂ h₃ h₁' h₂' h₃') h₄ (mul_nonneg (mul_nonneg h₁' h₂') h₃') h₄'

/-- `y ≤ 1` (the width of the tests). -/
lemma dpn_yle {N : ℕ} (hN : 2 ≤ N) {Pg Pξ b U y : ℝ} (hPg1 : 1 ≤ Pg) (hPg : Pg ≤ sc (EStar * eP) N)
    (hPξ1 : 1 ≤ Pξ) (hPξdef : Pξ = sc (xiStar * eP) N) (hbdef : b = sc eb N) (hU0 : 0 < U)
    (hU : sc eU N ≤ U) (hy : y = 40 * Pg * max 1 U⁻¹ * Pξ * b)
    (hF6 : 40 * sc (EStar * eP + -eU + xiStar * eP + eb) N ≤ 1) : y ≤ 1 := by
  have hN1 : 1 ≤ N := by omega
  have hsU0 : 0 < sc eU N := dps_sc_pos hN _
  have hineg : sc (-eU) N = (sc eU N)⁻¹ := by
    unfold sc; rw [Real.rpow_neg (by positivity)]
  have heU : eU < 0 := by norm_num [eU, eta]
  have hM : max 1 U⁻¹ ≤ sc (-eU) N := by
    apply max_le
    · exact dpn_ge_one hN1 (by linarith)
    · rw [hineg]; exact (inv_le_inv₀ hU0 hsU0).2 hU
  have h4 : Pg * max 1 U⁻¹ * Pξ * b ≤ sc (EStar * eP) N * sc (-eU) N * sc (xiStar * eP) N * sc eb N := by
    have hM0 : 0 ≤ max 1 U⁻¹ := le_trans zero_le_one (le_max_left _ _)
    have hPg0 : 0 ≤ Pg := by linarith
    have hPξ0 : 0 ≤ Pξ := by linarith
    have hb0 : 0 ≤ b := by rw [hbdef]; exact (dps_sc_pos hN _).le
    have hs0 : 0 ≤ sc (EStar * eP) N := (dps_sc_pos hN _).le
    have hs1 : 0 ≤ sc (-eU) N := (dps_sc_pos hN _).le
    have hs2 : 0 ≤ sc (xiStar * eP) N := (dps_sc_pos hN _).le
    have k1 : Pg * max 1 U⁻¹ ≤ sc (EStar * eP) N * sc (-eU) N :=
      mul_le_mul hPg hM hM0 hs0
    have k2 : Pg * max 1 U⁻¹ * Pξ ≤ sc (EStar * eP) N * sc (-eU) N * sc (xiStar * eP) N :=
      mul_le_mul k1 (by rw [hPξdef]) hPξ0 (mul_nonneg hs0 hs1)
    exact mul_le_mul k2 (by rw [hbdef]) hb0 (mul_nonneg (mul_nonneg hs0 hs1) hs2)
  have h5 : sc (EStar * eP) N * sc (-eU) N * sc (xiStar * eP) N * sc eb N
      = sc (EStar * eP + -eU + xiStar * eP + eb) N := by
    rw [dpn_prod hN1, dpn_prod hN1, dpn_prod hN1]
  have : y ≤ 40 * sc (EStar * eP + -eU + xiStar * eP + eb) N := by
    rw [hy]
    have := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 40)
    rw [h5] at this
    linarith [this]
  linarith

/-- The bound `N^(-m) ≤ D2`. -/
lemma dpn_hbound {N : ℕ} (hN : 2 ≤ N) {Pf Pg Hs U D2 : ℝ} (m : ℕ) (hm : 7 ≤ m)
    (hPf1 : 1 ≤ Pf) (hPf : Pf ≤ sc (EStar * eP) N) (hPg : 1 ≤ Pg) (hHs : Hs = sc eH N)
    (hU0 : 0 < U) (hU1 : U ≤ sc (1 / 10) N) (hD2 : D2 = Hs * Pg / (Pf ^ 2 * U ^ 3)) :
    sc (-(m : ℝ)) N ≤ D2 := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hs0 : 0 ≤ sc (1 / 10) N := (dps_sc_pos hN _).le
  have hQ : 0 < Pf ^ 2 * U ^ 3 := by positivity
  have k1 : Pf ^ 2 ≤ sc (EStar * eP) N * sc (EStar * eP) N := by
    rw [sq]; exact mul_le_mul hPf hPf (by linarith) ((dps_sc_pos hN _).le)
  have k2 : U ^ 3 ≤ sc (1 / 10 + 1 / 10) N * sc (1 / 10) N := by
    have e : sc (1 / 10) N * sc (1 / 10) N = sc (1 / 10 + 1 / 10) N := dpn_prod hN1 _ _
    have : U ^ 3 = U * U * U := by ring
    rw [this, ← e]
    have hU2 : U * U ≤ sc (1 / 10) N * sc (1 / 10) N := mul_le_mul hU1 hU1 hU0.le hs0
    exact mul_le_mul hU2 hU1 hU0.le (by positivity)
  have hA : Pf ^ 2 * U ^ 3 ≤ N * Hs := by
    have e2 : sc (1 / 10 + 1 / 10) N * sc (1 / 10) N = sc (1 / 10 + 1 / 10 + 1 / 10) N :=
      dpn_prod hN1 _ _
    rw [dpn_prod hN1 (EStar * eP) (EStar * eP)] at k1
    have h1 : Pf ^ 2 * U ^ 3 ≤ sc (EStar * eP + EStar * eP) N * sc (1 / 10 + 1 / 10 + 1 / 10) N := by
      rw [← e2]
      exact mul_le_mul k1 k2 (pow_nonneg hU0.le 3) (dps_sc_pos hN _).le
    have h2 : sc (EStar * eP + EStar * eP) N * sc (1 / 10 + 1 / 10 + 1 / 10) N
        = sc (EStar * eP + EStar * eP + (1 / 10 + 1 / 10 + 1 / 10)) N := dpn_prod hN1 _ _
    have h3 : sc (EStar * eP + EStar * eP + (1 / 10 + 1 / 10 + 1 / 10)) N ≤ sc (1 + eH) N := by
      apply dps_sc_mono hN1
      norm_num [EStar, eP, eH, eta]
    have h4 : sc (1 + eH) N = N * Hs := by
      rw [← dpn_prod hN1 1 eH, hHs, show sc (1 : ℝ) N = (N : ℝ) by unfold sc; exact Real.rpow_one _]
    linarith
  have hinv : sc (-1) N * N = 1 := by
    unfold sc; rw [Real.rpow_neg (by positivity), Real.rpow_one, inv_mul_cancel₀ (by positivity)]
  have hm1 : sc (-(m : ℝ)) N ≤ sc (-1) N := by
    apply dps_sc_mono hN1
    have : (7 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hsn : 0 ≤ sc (-1) N := (dps_sc_pos hN _).le
  rw [hD2, le_div_iff₀ hQ]
  have hHsnn : 0 ≤ Hs := by rw [hHs]; exact (dps_sc_pos hN _).le
  calc sc (-(m : ℝ)) N * (Pf ^ 2 * U ^ 3) ≤ sc (-1) N * (Pf ^ 2 * U ^ 3) :=
        mul_le_mul_of_nonneg_right hm1 hQ.le
    _ ≤ sc (-1) N * (N * Hs) := mul_le_mul_of_nonneg_left hA hsn
    _ = (sc (-1) N * N) * Hs := by ring
    _ = Hs := by rw [hinv, one_mul]
    _ ≤ Hs * Pg := le_mul_of_one_le_right hHsnn hPg

end ChaosF.Proofs

end
