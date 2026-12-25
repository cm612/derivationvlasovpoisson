module

public import ChaosF.Section4.FrameDefs

/-! Exponent bookkeeping for `work_to_signed`. -/

@[expose] public section

namespace ChaosF.Proofs
open Set Real

/-- `y = D p_+^{1/3}`. -/
noncomputable def wts_y (N : ℕ) : ℝ := scD N * pPlus (scH N) N ^ (1 / 3 : ℝ)

lemma wts_mu {N : ℕ} (hN : 1 ≤ N) : 1 ≤ muPlus (scH N) N ∧ muPlus (scH N) N ≤ 2 * (N:ℝ) ^ (19 / 1000 : ℝ) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hH : 0 < scH N := by unfold scH powScale; positivity
  have hD : 0 < scD N * scW N ^ (-(2 / 3 : ℝ)) := by unfold scD scW powScale; positivity
  have hc0 : 0 < hc (scH N) N := lt_min hH hD
  have h1 : 1 ≤ (N:ℝ) ^ (19 / 1000 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  refine ⟨le_add_of_nonneg_right (div_nonneg hH.le hc0.le), ?_⟩
  have h2 : scH N / hc (scH N) N ≤ (N:ℝ) ^ (19 / 1000 : ℝ) := by
    rw [div_le_iff₀ hc0]
    unfold hc
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (le_mul_of_one_le_left hH.le h1) ?_
    unfold scH scD scW powScale
    rw [← Real.rpow_mul hn.le, ← Real.rpow_add hn, ← Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  unfold muPlus
  linarith

lemma wts_y_facts {N : ℕ} (hN : 1 ≤ N) :
    0 < wts_y N ∧ wts_y N ^ 3 = charge N * pPlus (scH N) N ∧ charge N * likelihoodScale N ≤ wts_y N ^ 3 ∧ scD N ≤ wts_y N ∧
      wts_y N ≤ 2 * (N:ℝ) ^ (-(29 / 100 : ℝ)) ∧ wts_y N * Real.sqrt (N * scH N) ≤ 2 * (N:ℝ) ^ (76 / 1000 : ℝ) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hmu1, hmu2⟩ := wts_mu hN
  have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hpP : likelihoodScale N ≤ pPlus (scH N) N := le_mul_of_one_le_right (by linarith) hmu1
  have hP1 : 1 ≤ pPlus (scH N) N := hp1.trans hpP
  have hP0 : 0 < pPlus (scH N) N := one_pos.trans_le hP1
  have hD0 : 0 < scD N := by unfold scD; positivity
  have hy0 : 0 < wts_y N := mul_pos hD0 (Real.rpow_pos_of_pos hP0 _)
  have hD3 : scD N ^ 3 = charge N := by
    change (scD N) ^ 3 = (N:ℝ)⁻¹
    unfold scD
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_neg_one]
    norm_num
  have hy3 : wts_y N ^ 3 = charge N * pPlus (scH N) N := by
    unfold wts_y
    rw [mul_pow, hD3, ← Real.rpow_natCast (pPlus (scH N) N ^ (1 / 3 : ℝ)), ← Real.rpow_mul hP0.le]
    norm_num
  have hq0 : 0 ≤ charge N := by rw [← hD3]; positivity
  -- upper bounds
  have hP : pPlus (scH N) N ≤ 2 * (N:ℝ) ^ (100315 * eta + 19 / 1000) := by
    unfold pPlus
    have : likelihoodScale N = (N:ℝ) ^ (100315 * eta) := rfl
    rw [this, Real.rpow_add hn]
    have h0 : (0:ℝ) ≤ (N:ℝ) ^ (100315 * eta) := by positivity
    calc _ ≤ (N:ℝ) ^ (100315 * eta) * (2 * (N:ℝ) ^ (19 / 1000 : ℝ)) := mul_le_mul_of_nonneg_left hmu2 h0
      _ = _ := by ring
  have hP3 : pPlus (scH N) N ^ (1 / 3 : ℝ) ≤ 2 * (N:ℝ) ^ ((100315 * eta + 19 / 1000) * (1 / 3)) := by
    refine (Real.rpow_le_rpow hP0.le hP (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    conv_rhs => rw [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hyu : wts_y N ≤ 2 * (N:ℝ) ^ (-(1 / 3 : ℝ) + (100315 * eta + 19 / 1000) * (1 / 3)) := by
    unfold wts_y
    rw [Real.rpow_add hn]
    refine (mul_le_mul_of_nonneg_left hP3 hD0.le).trans_eq ?_
    unfold scD
    ring
  refine ⟨hy0, hy3, ?_, ?_, ?_, ?_⟩
  · rw [hy3]; exact mul_le_mul_of_nonneg_left hpP hq0
  · exact le_mul_of_one_le_right hD0.le (Real.one_le_rpow hP1 (by norm_num))
  · refine hyu.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  · have hs : Real.sqrt (N * scH N) = (N:ℝ) ^ ((1 + (-260880) * eta) * (1 / 2)) := by
      have h1 : (N:ℝ) * scH N = (N:ℝ) ^ (1 + (-260880) * eta) := by
        rw [Real.rpow_add hn, Real.rpow_one]
        unfold scH powScale
        norm_num
      rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]
    rw [hs]
    refine (mul_le_mul_of_nonneg_right hyu (by positivity)).trans ?_
    rw [mul_assoc, ← Real.rpow_add hn]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])

lemma wts_sqrt_CPlus {β : ℝ} (hβ : BetaRange β) {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (scH N) * CPlus (coreRadius β N) (scH N) (scd N) N ≤ 13 * likelihoodScale N * (N:ℝ) ^ (-(2 / 100 : ℝ)) := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp1 : 1 ≤ likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  set p := likelihoodScale N with hp
  have hmono {a b : ℝ} (h : a ≤ b) : (N:ℝ) ^ a ≤ (N:ℝ) ^ b := Real.rpow_le_rpow_of_exponent_le hn1 h
  have hH : scH N = (N:ℝ) ^ ((-260880) * eta) := by unfold scH powScale; norm_num
  have hd : scd N = (N:ℝ) ^ ((-370559) * eta) := by unfold scd powScale; norm_num
  have hH0 : 0 < scH N := by rw [hH]; positivity
  have hsH : Real.sqrt (scH N) = (N:ℝ) ^ ((-260880) * eta * (1 / 2)) := by
    rw [hH, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]
  -- first term
  have h1 : Real.sqrt (scH N) * Real.sqrt (N * scH N ^ 3) ≤ (N:ℝ) ^ (-(2 / 100 : ℝ)) := by
    have he : Real.sqrt (scH N) * Real.sqrt (N * scH N ^ 3) = (N:ℝ) ^ ((1:ℝ) / 2) * scH N ^ 2 := by
      rw [← Real.sqrt_mul hH0.le, show scH N * ((N:ℝ) * scH N ^ 3) = N * (scH N ^ 2) ^ 2 by ring, Real.sqrt_mul hn.le,
        Real.sqrt_sq (sq_nonneg _), Real.sqrt_eq_rpow]
    rw [he, hH, ← Real.rpow_natCast ((N:ℝ) ^ ((-260880) * eta)), ← Real.rpow_mul hn.le, ← Real.rpow_add hn]
    exact hmono (by norm_num [eta])
  -- Omega
  have hOm : Omega (coreRadius β N) (scH N) N ≤ 2 * (N:ℝ) ^ (258 / 1000 : ℝ) := by
    unfold Omega
    have h2 : (scH N ^ 5 * charge N ^ 2 / (likelihoodScale N * coreRadius β N ^ 6)) ^ (1 / 4 : ℝ) ≤ (N:ℝ) ^ (258 / 1000 : ℝ) := by
      have hq : charge N = (N:ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; rfl
      have he : coreRadius β N = (N:ℝ) ^ (-β) := rfl
      have hl : likelihoodScale N = (N:ℝ) ^ (100315 * eta) := rfl
      rw [hq, he, hl, hH]
      simp only [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
      rw [← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_sub hn, ← Real.rpow_mul hn.le]
      refine hmono ?_
      norm_num [eta]
      linarith [hβ.2]
    have h3 : 1 ≤ (N:ℝ) ^ (258 / 1000 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    linarith
  have hOm0 : 0 ≤ Omega (coreRadius β N) (scH N) N := by
    unfold Omega
    have : 0 ≤ coreRadius β N := by unfold coreRadius; positivity
    have : 0 ≤ charge N := inv_nonneg.mpr (Nat.cast_nonneg _)
    have : 0 ≤ likelihoodScale N := by linarith
    positivity
  have ha0 : a0 (scd N) N + scH N ≤ 3 * (N:ℝ) ^ (-(2588 / 10000 : ℝ)) := by
    unfold a0
    have h2 : scD N * likelihoodScale N ^ (1 / 3 : ℝ) ≤ (N:ℝ) ^ (-(2588 / 10000 : ℝ)) := by
      have hl : likelihoodScale N = (N:ℝ) ^ (100315 * eta) := rfl
      rw [hl]
      unfold scD
      rw [← Real.rpow_mul hn.le, ← Real.rpow_add hn]
      exact hmono (by norm_num [eta])
    have h3 : charge N / scd N ^ 2 ≤ (N:ℝ) ^ (-(2588 / 10000 : ℝ)) := by
      have hq : charge N = (N:ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; rfl
      rw [hq, hd, ← Real.rpow_natCast ((N:ℝ) ^ ((-370559) * eta)), ← Real.rpow_mul hn.le, ← Real.rpow_sub hn]
      exact hmono (by norm_num [eta])
    have h4 : scH N ≤ (N:ℝ) ^ (-(2588 / 10000 : ℝ)) := by rw [hH]; exact hmono (by norm_num [eta])
    linarith
  have ha00 : 0 ≤ a0 (scd N) N + scH N := by
    unfold a0
    have : 0 ≤ scD N := by unfold scD; positivity
    have : 0 ≤ charge N := inv_nonneg.mpr (Nat.cast_nonneg _)
    have : 0 ≤ likelihoodScale N := by linarith
    positivity
  unfold CPlus
  rw [mul_add]
  have h2 : Real.sqrt (scH N) * (likelihoodScale N * Omega (coreRadius β N) (scH N) N * (a0 (scd N) N + scH N)) ≤
      6 * p * (N:ℝ) ^ (-(2 / 100 : ℝ)) * 2 := by
    have h3 : Real.sqrt (scH N) * (p * Omega (coreRadius β N) (scH N) N * (a0 (scd N) N + scH N)) ≤
        (N:ℝ) ^ ((-260880) * eta * (1 / 2)) * (p * (2 * (N:ℝ) ^ (258 / 1000 : ℝ)) * (3 * (N:ℝ) ^ (-(2588 / 10000 : ℝ)))) := by
      rw [hsH]
      refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hOm (by linarith)) ha0 ha00 ?_) (by positivity)
      have : 0 ≤ p := by linarith
      positivity
    refine h3.trans ?_
    have h4 : (N:ℝ) ^ ((-260880) * eta * (1 / 2)) * (N:ℝ) ^ (258 / 1000 : ℝ) * (N:ℝ) ^ (-(2588 / 10000 : ℝ)) ≤ (N:ℝ) ^ (-(2 / 100 : ℝ)) := by
      rw [← Real.rpow_add hn, ← Real.rpow_add hn]
      exact hmono (by norm_num [eta])
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 6 * p by linarith)
    have h6 : 0 ≤ p * (N:ℝ) ^ (-(2 / 100 : ℝ)) := mul_nonneg (by linarith) (by positivity)
    nlinarith [h5, h6]
  have h7 : (N:ℝ) ^ (-(2 / 100 : ℝ)) ≤ p * (N:ℝ) ^ (-(2 / 100 : ℝ)) := le_mul_of_one_le_left (by positivity) hp1
  nlinarith [h1.trans h7, h2]

end ChaosF.Proofs
