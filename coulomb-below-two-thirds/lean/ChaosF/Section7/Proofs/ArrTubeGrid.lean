module

public import ChaosF.Section7.Proofs.ArrVisitGrid
public import ChaosF.Section7.Proofs.OutSmallRow
public import ChaosF.Section7.Proofs.PthScales

/-! # Dyadic test parameters for reference tubes -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset S6 S7

theorem arr_tube_grid :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ E : Env, BetaRange E.β →
      ∃ K : Finset (ℝ × ℝ × ℝ), (K.card : ℝ) ≤ C * logScale N ^ 3 ∧
        (K.card : ℝ) ≤ (N : ℝ) ^ 15 ∧
        (∀ p ∈ K, p.1 ∈ Icc (E.ε N) (scRho N) ∧ p.2.1 ∈ Icc (scRf N) (N : ℝ) ∧
          p.2.1 / scTau N ≤ p.2.2) ∧
        ∀ z ∈ Icc (E.ε N) (scRho N), ∀ y ∈ Icc (scRf N) (N : ℝ), ∀ u,
          y / scTau N ≤ u → u ≤ max (y / scTau N) (8 * logScale N ^ 2) →
          ∃ p ∈ K, z ≤ p.1 ∧ p.1 ≤ 2*z ∧ y ≤ p.2.1 ∧ p.2.1 ≤ 2*y ∧
            u ≤ p.2.2 ∧ p.2.2 ≤ 2*u ∧ (y ≤ scTau N → p.2.1 ≤ scTau N) := by
  classical
  obtain ⟨Ns, hs⟩ := pth_log_small 8 2 2 (by norm_num)
  obtain ⟨Nc, hc⟩ := pth_log_small 1872 15 3 (by norm_num)
  refine ⟨1872, by norm_num, Ns + Nc, ?_⟩
  intro N hN hN₂ E hβ
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN₂
  have hn₀ : (0 : ℝ) < N := by linarith
  have hn₁ : (1 : ℝ) ≤ N := by linarith
  have hN_sq : (1 : ℝ) ≤ (N : ℝ)^2 := one_le_pow₀ hn₁
  have hL := st_logScale_one (N := N) hN₂
  have hε : (N : ℝ)⁻¹ ≤ E.ε N := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith [hβ.2])
  have hερ : E.ε N ≤ scRho N := by
    apply Real.rpow_le_rpow_of_exponent_le hn₁
    have := hβ.1
    norm_num [eta]
    linarith
  have hρ₁ : scRho N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hRf : (N : ℝ)⁻¹ ≤ scRf N := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hτ₀ : 0 < scTau N := Real.rpow_pos_of_pos hn₀ _
  have hτ₁ : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hτinv : (N : ℝ)⁻¹ ≤ scTau N :=
    hRf.trans (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta]))
  have hRfτ : scRf N ≤ scTau N := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hτN : scTau N ≤ N := hτ₁.trans (by linarith)
  have hs' := hs N (by omega)
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hs'
  have hsN : 8 * logScale N ^ 2 ≤ (N : ℝ)^2 :=
    ((div_le_iff₀ (by positivity)).mp hs').trans (by nlinarith)
  obtain ⟨R, hR, hRm, hRc⟩ := out_small_row_grid hN₂ hε hερ (hρ₁.trans (by linarith))
  obtain ⟨Y, hY, hYm, hYc⟩ := out_small_row_grid hN₂ hRf (hRfτ.trans hτN) (by
    nlinarith only [mul_nonneg hn₀.le (show 0 ≤ (N : ℝ) - 1 by linarith), hn])
  obtain ⟨U, hU, _, hUc⟩ := out_small_row_grid hN₂ (le_rfl : (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹)
    ((inv_le_one_of_one_le₀ hn₁).trans hN_sq) (by linarith)
  let Y' := insert (scTau N) Y
  have hY' : (Y'.card : ℝ) ≤ 13 * logScale N := by
    have h := (Nat.cast_le.mpr (card_insert_le (s := Y) (a := scTau N)) :
      (Y'.card : ℝ) ≤ ((Y.card + 1 : ℕ) : ℝ))
    rw [Nat.cast_succ] at h
    linarith
  have hY'm (q : ℝ) (hq : q ∈ Y') : q ∈ Icc (scRf N) (N : ℝ) := by
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨hRfτ, hτN⟩
    · exact hYm _ hq
  let f (p : ℝ × ℝ × ℝ) := (p.1, p.2.1, max p.2.2 (p.2.1 / scTau N))
  let K := (R ×ˢ Y' ×ˢ U).image f
  have hK : (K.card : ℝ) ≤ 1872 * logScale N ^ 3 := by
    calc
      _ ≤ (((R ×ˢ Y' ×ˢ U).card : ℕ) : ℝ) := Nat.cast_le.mpr card_image_le
      _ = (R.card : ℝ) * ((Y'.card : ℝ) * (U.card : ℝ)) := by simp only [card_product, Nat.cast_mul]
      _ ≤ (12 * logScale N) * ((13 * logScale N) * (12 * logScale N)) := by
        exact mul_le_mul hR (mul_le_mul hY' hU (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have hc' := hc N (by omega)
  rw [show (15 : ℝ) = (15 : ℕ) by norm_num, Real.rpow_natCast] at hc'
  have hKN : (K.card : ℝ) ≤ (N : ℝ)^15 :=
    hK.trans (((div_le_iff₀ (by positivity)).mp hc').trans (mul_le_of_le_one_left (by positivity) (by norm_num)))
  refine ⟨K, hK, hKN, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨r, q, v⟩, hm, rfl⟩ := mem_image.mp hp
    obtain ⟨hr, hqv⟩ := mem_product.mp hm
    obtain ⟨hq, _⟩ := mem_product.mp hqv
    exact ⟨hRm r hr, hY'm q hq, le_max_right _ _⟩
  · intro z hz y hy u hlu huu
    obtain ⟨r, hr, hzr, hrz⟩ := hRc z hz
    obtain ⟨q₀, hq₀, hyq₀, hq₀y⟩ := hYc y hy
    have hq : ∃ q ∈ Y', y ≤ q ∧ q ≤ 2*y ∧ (y ≤ scTau N → q ≤ scTau N) := by
      by_cases hcut : y ≤ scTau N ∧ scTau N < q₀
      · exact ⟨scTau N, mem_insert_self _ _, hcut.1, hcut.2.le.trans hq₀y, fun _ => le_rfl⟩
      · exact ⟨q₀, mem_insert_of_mem hq₀, hyq₀, hq₀y, fun hyτ => le_of_not_gt (fun hgt => hcut ⟨hyτ,hgt⟩)⟩
    obtain ⟨q, hq, hyq, hqy, hqτ⟩ := hq
    have hy₀ : 0 < y := (inv_pos.mpr hn₀).trans_le (hRf.trans hy.1)
    have hu₀ : (N : ℝ)⁻¹ ≤ u := (hRf.trans hy.1).trans
      (((le_div_iff₀ hτ₀).mpr (mul_le_of_le_one_right hy₀.le hτ₁)).trans hlu)
    have huN : u ≤ (N : ℝ)^2 := huu.trans (max_le (by
      calc
        _ ≤ (N : ℝ) / scTau N := div_le_div_of_nonneg_right hy.2 hτ₀.le
        _ ≤ (N : ℝ) / (N : ℝ)⁻¹ := div_le_div_of_nonneg_left hn₀.le (inv_pos.mpr hn₀) hτinv
        _ = _ := by rw [div_inv_eq_mul, pow_two]) hsN)
    obtain ⟨v, hv, huv, hvu⟩ := hUc u ⟨hu₀, huN⟩
    refine ⟨f (r,q,v), mem_image.mpr ⟨(r,q,v), mem_product.mpr ⟨hr, mem_product.mpr ⟨hq,hv⟩⟩, rfl⟩,
      hzr, hrz, hyq, hqy, huv.trans (le_max_left _ _), max_le hvu ?_, hqτ⟩
    calc
      q / scTau N ≤ (2*y) / scTau N := div_le_div_of_nonneg_right hqy hτ₀.le
      _ = 2 * (y / scTau N) := mul_div_assoc ..
      _ ≤ 2*u := mul_le_mul_of_nonneg_left hlu (by norm_num)

end ChaosF.Proofs
