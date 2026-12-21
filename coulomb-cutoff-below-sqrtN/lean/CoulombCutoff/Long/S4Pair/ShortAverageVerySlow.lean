module

public import CoulombCutoff.Long.S4Pair.CapAux
public import CoulombCutoff.Long.S2Law.ParametersAux

/-! # The very-slow close-shell contribution in rev3 §4.7 -/

@[expose] public section

namespace CoulombCutoff
open scoped Classical

/-- The spatial projection radius of a very-slow close-shell visit fits the occupation
cylinder. Its velocity radius is doubled to include equality at the speed threshold. -/
theorem shortAvg_verySlow_scales {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : 0 ≤ κ) {N : ℕ} (hN : 1 ≤ N) :
    lScale N ^ (-20 : ℝ) + mLong β κ N * lScale N ^ (-5 : ℝ) ≤ 2 * etaScale β N ∧
      (N : ℝ) * etaScale β N ^ 3 * (2 * lScale N ^ (-5 : ℝ)) ^ 3 ≤ 8 := by
  obtain ⟨hL0, hL1, -, -, hlogη, -⟩ := largecost_logs β κ hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hη0 : 0 < etaScale β N := by
    unfold etaScale cutoffScale
    positivity
  have hη : etaScale β N = lScale N ^ (-(21 * (1 - β))) := by
    have hl := Real.log_rpow (y := -(21 * (1 - β))) hL0
    exact (Real.log_injOn_pos hη0 (Real.rpow_pos_of_pos hL0 _)) (hlogη.trans hl.symm)
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale
    rw [← Real.rpow_mul hN0.le]
    norm_num
  have he : 10 ≤ eExp β κ := by
    have hy : 0 ≤ yExp β := (yExp_mem_Icc hβ).1
    have hmax := le_max_right (21 - 3 * aStar β / 2) ((21 + 3 * yExp β) / 2)
    unfold eExp eZero
    linarith
  constructor
  · have h1 : lScale N ^ (-20 : ℝ) ≤ etaScale β N := by
      rw [hη]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hβ.1])
    have h2 : mLong β κ N * lScale N ^ (-5 : ℝ) ≤ etaScale β N := by
      rw [mLong, ← Real.rpow_add hL0, hη]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [hβ.1])
    linarith
  · calc
      _ = 8 * ((N : ℝ) * etaScale β N ^ 3 * (lScale N ^ (-5 : ℝ)) ^ 3) := by ring
      _ = 8 * (lScale N ^ (42 + (-(21 * (1 - β))) * 3 + (-5) * 3 : ℝ)) := by
        rw [hη, hNL, ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_mul_natCast hL0.le,
          ← Real.rpow_add hL0, ← Real.rpow_add hL0]
        norm_num
      _ ≤ 8 := by
        have h : lScale N ^ (42 + (-(21 * (1 - β))) * 3 + (-5) * 3 : ℝ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith [hβ.2])
        linarith

/-- At fixed shifted marks satisfying the occupation bound, the labels in the very-slow
close-shell branch have logarithmic row cardinality. A visit anywhere in [0,m] is enough;
neither the pair weights nor the selection of an omitted set enter the proof. -/
theorem shortAvg_verySlow_count {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {β κ C₁ C₂ t r L : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 ≤ κ)
    (hC₁ : 48 * (L + 1) < C₁) (hC₂ : 0 ≤ C₂) (hL : 0 ≤ L)
    (hk : (L + 1) * 3 * mLong β κ N ≤ 1 / 32)
    (hLip : ∀ s ∈ Set.Icc (0 : ℝ) (mLong β κ N), ∀ x y : Pos,
      ‖selfField c.ω c.f (t + s) x - selfField c.ω c.f (t + s) y‖ ≤ L * ‖x - y‖)
    (hr : 0 < r) (hr20 : r ≤ lScale N ^ (-20 : ℝ)) (Z : Config N)
    (hocc : OccupationCondition β C₁ C₂ Z) (i : Fin N) :
    (((Finset.univ.erase i).filter (fun j =>
      ‖(Z i).2 - (Z j).2‖ ≤ lScale N ^ (-5 : ℝ) ∧
      ∃ s ∈ Set.Icc (0 : ℝ) (mLong β κ N), ‖c.relPos t s (Z i) (Z j)‖ ≤ 3 * r)).card : ℝ)
      ≤ C₂ * (Real.log N + 8) := by
  classical
  set q := lScale N ^ (-5 : ℝ) with hq
  have hL1 : 1 ≤ lScale N := lScale_one_le hN
  have hq0 : 0 < q := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos hL1) _
  have hq1 : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  have hm : 0 < mLong β κ N := capAux_mLong_pos β κ hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hη0 : 0 < etaScale β N := by
    unfold etaScale cutoffScale
    positivity
  obtain ⟨hscale, hm0⟩ := shortAvg_verySlow_scales hβ hκ hN
  have hCount := hocc (Z i).1 (Z i).2 (2 * q) (by linarith) (by linarith)
  refine le_trans ?_ (hCount.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm0) hC₂))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro j hj
  obtain ⟨-, hu, hvis⟩ := Finset.mem_filter.mp hj
  obtain ⟨hx, -, -⟩ := visitProj_gen hchar hL hm (by norm_num : (1 : ℝ) ≤ 3)
    hk hLip hr (Z i) (Z j) hvis
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · rw [norm_sub_rev]
    have hsum : r + mLong β κ N * ‖(Z i).2 - (Z j).2‖ ≤ 2 * etaScale β N :=
      (add_le_add hr20 (mul_le_mul_of_nonneg_left hu hm.le)).trans hscale
    calc
      _ ≤ 8 * 3 * (L + 1) * (r + mLong β κ N * ‖(Z i).2 - (Z j).2‖) := hx
      _ ≤ (8 * 3 * (L + 1)) * (2 * etaScale β N) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (48 * (L + 1)) * etaScale β N := by ring
      _ < _ := mul_lt_mul_of_pos_right hC₁ hη0
  · rw [norm_sub_rev]
    exact hu.trans_lt (by linarith)

/-- The factor left after the logarithmic particle count is at most a fixed negative
power of L, uniformly throughout the rev3 parameter range. -/
theorem shortAvg_verySlow_prefactor {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    (Real.log N + 8) / ((N : ℝ) * mLong β κ N * cutoffScale β N) ≤
      50 * lScale N ^ (-3 : ℝ) := by
  obtain ⟨hL0, hL1, hlogN, hlogε, -, -, -, -, hlogm, -⟩ := largecost_logs β κ hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm0 : 0 < mLong β κ N := capAux_mLong_pos β κ hN
  have hε0 : 0 < cutoffScale β N := capAux_cutoffScale_pos β hN
  have hβ1 := hβ.1
  have hβ2 := hβ.2
  have hκ2 := hκ.2
  have he : 4 ≤ 42 - eExp β κ - 42*β := by
    unfold eExp eZero aStar yExp
    obtain h | h := le_total (21 - 3 * ((42 + 4*(42*β - 21))/11) / 2)
      ((21 + 3*(42*β - 21))/2)
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  have hone : (0 : ℝ) ≤ Real.log (lScale N) := Real.log_nonneg hL1
  have hden : lScale N ^ (4 : ℝ) ≤ (N : ℝ) * mLong β κ N * cutoffScale β N := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hL0 _) (mul_pos (mul_pos hN0 hm0) hε0),
      Real.log_rpow hL0, Real.log_mul (mul_pos hN0 hm0).ne' hε0.ne',
      Real.log_mul hN0.ne' hm0.ne', hlogN, hlogm, hlogε]
    nlinarith [mul_nonneg (sub_nonneg.mpr he) hone]
  have hnum : Real.log N + 8 ≤ 50 * lScale N := by
    rw [hlogN]
    linarith [Real.log_le_sub_one_of_pos hL0]
  have hd0 : 0 < lScale N ^ (4 : ℝ) := Real.rpow_pos_of_pos hL0 _
  calc
    _ ≤ 50 * lScale N / ((N : ℝ) * mLong β κ N * cutoffScale β N) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ 50 * lScale N / (lScale N ^ (4 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hd0 hden
    _ = _ := by
      rw [show 50 * lScale N = 50 * lScale N ^ (1 : ℝ) by simp,
        mul_div_assoc, ← Real.rpow_sub hL0]
      norm_num

/-- Convert a logarithmic row count to a weighted row bound, including any branch masks. -/
theorem shortAvg_verySlow_sum {ι : Type*} (S : Finset ι) (cost : ι → ℝ)
    {A B : ℝ} (hB : 0 ≤ B) (hA : (S.card : ℝ) ≤ A)
    (hcost : ∀ i ∈ S, cost i ≤ B) :
    (∑ i ∈ S, cost i) ≤ A * B := by
  calc
    _ ≤ ∑ _i ∈ S, B := Finset.sum_le_sum hcost
    _ = (S.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hB

/-- A shell envelope with the usual short-window pair cap yields a small very-slow row. -/
theorem shortAvg_verySlow_row {ι : Type*} (S : Finset ι) (cost : ι → ℝ)
    {β κ C₂ C σ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) (hC₂ : 0 ≤ C₂) (hC : 0 ≤ C)
    (hcount : (S.card : ℝ) ≤ C₂ * (Real.log N + 8))
    (hcost : ∀ i ∈ S, cost i ≤
      C * lScale N ^ σ / ((N : ℝ) * mLong β κ N * cutoffScale β N)) :
    (∑ i ∈ S, cost i) ≤ 50 * C₂ * C * lScale N ^ (σ - 3) := by
  have hL0 := (largecost_logs β κ hN).1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm0 : 0 < mLong β κ N := capAux_mLong_pos β κ hN
  have hε0 : 0 < cutoffScale β N := capAux_cutoffScale_pos β hN
  have hC0 : 0 ≤ C₂ * C * lScale N ^ σ := by positivity
  calc
    _ ≤ (C₂ * (Real.log N + 8)) *
        (C * lScale N ^ σ / ((N : ℝ) * mLong β κ N * cutoffScale β N)) :=
      shortAvg_verySlow_sum S cost (by positivity) hcount hcost
    _ = (C₂ * C * lScale N ^ σ) *
        ((Real.log N + 8) / ((N : ℝ) * mLong β κ N * cutoffScale β N)) := by ring
    _ ≤ (C₂ * C * lScale N ^ σ) * (50 * lScale N ^ (-3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (shortAvg_verySlow_prefactor hβ hκ hN) hC0
    _ = _ := by
      rw [show (C₂ * C * lScale N ^ σ) * (50 * lScale N ^ (-3 : ℝ)) =
        50 * C₂ * C * (lScale N ^ σ * lScale N ^ (-3 : ℝ)) by ring, ← Real.rpow_add hL0]
      rfl

/-- Weighting the uncentred shell gradient by the acceleration and velocity-shift
bounds gives the exact two-body pair cap in rev3 §4.7. The velocity factors may both
be taken as one for a very-slow close-shell visit. -/
theorem shortAvg_twoBody_pairCap {N m r Λ U V M B X Y b e : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hr : 0 < r) (hU : 0 < U) (hV : 0 < V)
    (_hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hb : b ≤ m * M) (he : e ≤ M)
    (hB : m * B ≤ Λ / (N * r * U))
    (hG : X + m⁻¹ * Y ≤ Λ / (N * r ^ 2 * V)) :
    B + X * b + Y * e ≤ (Λ / (N * m * r)) * (U⁻¹ + m ^ 2 * M / (r * V)) := by
  have hb' : B ≤ Λ / (N * r * U) / m := by
    rw [le_div_iff₀ hm]
    simpa [mul_comm] using hB
  have h1 := mul_le_mul_of_nonneg_left hb hX
  have h2 := mul_le_mul_of_nonneg_left he hY
  have h3 := mul_le_mul_of_nonneg_left hG (mul_nonneg hm.le hM)
  calc
    _ ≤ Λ / (N * r * U) / m + (X * (m * M) + Y * M) := by linarith
    _ = Λ / (N * r * U) / m + m * M * (X + m⁻¹ * Y) := by field_simp
    _ ≤ Λ / (N * r * U) / m + m * M * (Λ / (N * r ^ 2 * V)) := by linarith
    _ = _ := by field_simp

/-- A very-slow visit does not need a gain in relative speed. -/
theorem shortAvg_twoBody_pairCap_noGain {N m r Λ M B X Y b e : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hr : 0 < r)
    (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hb : b ≤ m * M) (he : e ≤ M)
    (hB : m * B ≤ Λ / (N * r))
    (hG : X + m⁻¹ * Y ≤ Λ / (N * r ^ 2))
    (hsc : m ^ 2 * M ≤ r) :
    B + X * b + Y * e ≤ 2 * Λ / (N * m * r) := by
  have h := shortAvg_twoBody_pairCap hN hm hr zero_lt_one zero_lt_one hΛ hM hX hY hb he
    (by simpa only [mul_one] using hB) (by simpa only [mul_one] using hG)
  simp only [inv_one, mul_one] at h
  have he' : m ^ 2 * M / r ≤ 1 := (div_le_one hr).2 hsc
  calc
    _ ≤ Λ / (N * m * r) * (1 + m ^ 2 * M / r) := h
    _ ≤ Λ / (N * m * r) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-- A positive shell visit time gives a witness in the closed window. This allows
envelopes using the visit time to be charged only to the counted labels. -/
theorem shortAvg_positive_visitTime {c : AvgCtx} {r m t : ℝ} {z z' : Phase}
    (h : 0 < visitTimeR c r m t z z') :
    ∃ s ∈ Set.Icc (0 : ℝ) m, ‖c.relPos t s z z'‖ ≤ r := by
  by_contra hn
  have he : {s : ℝ | ‖c.relPos t s z z'‖ ≤ r} ∩ Set.Ioc 0 m = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun s hs => ?_
    exact hn ⟨s, ⟨hs.2.1.le, hs.2.2⟩, hs.1⟩
  rw [visitTimeR, he, MeasureTheory.measure_empty, ENNReal.toReal_zero] at h
  exact (lt_irrefl _ h)

end CoulombCutoff

