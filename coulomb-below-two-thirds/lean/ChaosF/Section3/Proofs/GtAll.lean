module

public import ChaosF.Section3.Proofs.GtAllBase

/-! # The structure `gg_AllTests` and the main theorem `gg_all` -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- The fields of the tests of all marks, for the labels outside `O`. -/
structure gg_AllTests {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (C : ℝ)
    (O : Finset (Fin N)) : Prop where
  speed : ∀ i, i ∉ O → ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖Z i‖ ≤ N
  ball : ∀ u ∈ Icc 0 (3 * sc eH N), ∀ x, ((ballCount φ t₀ Z (live O fun _ => True) u (10 * logScale N * scD N) x).card : ℝ) ≤ C * logScale N ^ 3
  tracks : ∀ e ∈ ({eWr, eW, eUm, eU} : Set ℝ), ∀ l : ℕ, let U := 2 ^ l * sc e N
    U ≤ (N : ℝ) ^ 5 → ∀ u₁ ∈ Icc 0 (3 * sc eH N), ∀ u₂ ∈ Icc u₁ (3 * sc eH N), u₂ - u₁ ≤ sc eh0 N / U → ∀ z : Phase, ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 →
      ((tubeCount φ t₀ Z (live O fun _ => True) (Icc u₁ u₂) (10000 * tubeWidth N (sc eb N) U) U z).card : ℝ) ≤ C * logScale N
  tracks_alpha : ∀ α : ℝ, (IsLevel N α ∨ α = 2 * cStar) → ∀ e ∈ ({eWr, eW, eUm, eU} : Set ℝ), ∀ l : ℕ, let U := 2 ^ l * sc e N
    U ≤ (N : ℝ) ^ 5 → ∀ u₁ ∈ Icc 0 (3 * sc eH N), ∀ u₂ ∈ Icc u₁ (3 * sc eH N), u₂ - u₁ ≤ sc (eh0 - α * eP) N / U → ∀ z : Phase, ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 →
      ((tubeCount φ t₀ Z (live O fun _ => True) (Icc u₁ u₂) (10000 * min (sc (eh0 - α * eP) N) (sc (eb + α / 2 * eP) N / min (U ^ (3 / 2 : ℝ)) 1)) U z).card : ℝ) ≤ C * logScale N
  tracks_short : ∀ l : ℕ, let U := 2 ^ l * sc eUm N
    U ≤ (N : ℝ) ^ 5 → ∀ u₁ ∈ Icc 0 (3 * sc eH N), ∀ u₂ ∈ Icc u₁ (3 * sc eH N), u₂ - u₁ ≤ sc ehs N / U → ∀ z : Phase, ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7 →
      ((tubeCount φ t₀ Z (live O fun _ => True) (Icc u₁ u₂) (10000 * (sc (ehs + eds) N / min 1 U)) U z).card : ℝ) ≤ C * logScale N



lemma gt_L_facts (N : ℕ) (hN : 2 ≤ N) :
    1 ≤ logScale N ∧ Real.log N ≤ logScale N ∧ logScale N ≤ 2 * N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < 2 * (N : ℝ) := by linarith
  unfold logScale RepulsiveChaos.logScale
  refine ⟨?_, ?_, ?_⟩
  · have he := Real.exp_one_lt_d9
    have h1 : Real.log (Real.exp 1) ≤ Real.log (2 * (N : ℝ)) :=
      Real.log_le_log (Real.exp_pos _) (by linarith)
    rw [Real.log_exp] at h1
    exact h1
  · exact Real.log_le_log (by linarith) (by linarith)
  · have := Real.log_le_sub_one_of_pos hpos
    linarith

lemma gt_A_nonneg {C₁ : ℝ} (hC₁ : 0 ≤ C₁) : 0 ≤ Real.exp 2 * (128 * (C₁ * 10 ^ 13)) :=
  mul_nonneg (Real.exp_pos 2).le (mul_nonneg (by norm_num) (mul_nonneg hC₁ (by norm_num)))

lemma gt_A2_nonneg {C₁ : ℝ} (hC₁ : 0 ≤ C₁) : 0 ≤ Real.exp 2 * (128 * (C₁ * 8000)) :=
  mul_nonneg (Real.exp_pos 2).le (mul_nonneg (by norm_num) (mul_nonneg hC₁ (by norm_num)))

lemma gt_fin_lin (A A2 Cb Lg L : ℝ) (hA : 0 ≤ A) (hA2 : 0 ≤ A2) (hCb : 0 ≤ Cb) (hL : 1 ≤ L)
    (hlog : Lg ≤ L) : A + Cb * Lg + 2 ≤ (A + A2 + Cb + 2) * L := by
  nlinarith [mul_nonneg hA (sub_nonneg.2 hL), mul_nonneg hA2 (le_trans zero_le_one hL),
    mul_nonneg hCb (sub_nonneg.2 hlog), sub_nonneg.2 hL]

lemma gt_fin_ball (A A2 Cb Lg M : ℝ) (hA : 0 ≤ A) (hA2 : 0 ≤ A2) (hCb : 0 ≤ Cb) (hM : 1 ≤ M)
    (hlog : Lg ≤ M) : A2 * M + Cb * Lg + 2 ≤ (A + A2 + Cb + 2) * M := by
  nlinarith [mul_nonneg hA (sub_nonneg.2 hM), mul_nonneg hCb (sub_nonneg.2 hlog),
    sub_nonneg.2 hM, mul_nonneg hA2 (le_trans zero_le_one hM)]

lemma gt_alpha_range {N : ℕ} {α : ℝ} (h : IsLevel N α ∨ α = 2 * cStar) : 0 ≤ α ∧ α ≤ EStar := by
  rcases h with h | h
  · exact ⟨h.1.1, h.1.2⟩
  · subst h
    norm_num [cStar, EStar]

/-- Tube count for a general width `10000 * min (sc x) (sc y / m)`. -/
lemma gt_tube_gen {N : ℕ} (hN : 40 ≤ N) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (O₀ O' : Finset (Fin N)) (hO : O₀ ⊆ O') (C₁ Cb : ℝ) (hor : GtOracle N φ t₀ Z O₀ C₁ Cb)
    (x y U : ℝ) (hx : -8 ≤ x) (hy : -8 ≤ y) (hxy : 1 + x + 2 * y ≤ 0) (hxe : x ≤ eh0)
    (hT : (10000 : ℝ) ≤ (N : ℝ) ^ (eWr - eh0)) (hUge : sc eWr N ≤ U)
    (hU5 : U ≤ (N : ℝ) ^ 5) (hU0 : 0 < U) (u₁ u₂ : ℝ) (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂)
    (hu₂ : u₂ ≤ 3 * sc eH N) (hdiv : u₂ - u₁ ≤ sc x N / U) (z : Phase)
    (hz : ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7) :
    ((tubeCount φ t₀ Z (live O' fun _ => True) (Icc u₁ u₂)
      (10000 * min (sc x N) (sc y N / min (U ^ (3 / 2 : ℝ)) 1)) U z).card : ℝ) ≤
      Real.exp 2 * (128 * (C₁ * 10 ^ 13)) + Cb * Real.log N + 2 := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsx : 0 < sc x N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hsy : 0 < sc y N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hm0 : 0 < min (U ^ (3 / 2 : ℝ)) 1 := lt_min (Real.rpow_pos_of_pos hU0 _) zero_lt_one
  have hm1 : min (U ^ (3 / 2 : ℝ)) 1 ≤ 1 := min_le_right _ _
  have hmin0 : 0 < min (sc x N) (sc y N / min (U ^ (3 / 2 : ℝ)) 1) :=
    lt_min hsx (div_pos hsy hm0)
  have hw0 : 0 < 10000 * min (sc x N) (sc y N / min (U ^ (3 / 2 : ℝ)) 1) :=
    mul_pos (by norm_num) hmin0
  have hwU : 10000 * min (sc x N) (sc y N / min (U ^ (3 / 2 : ℝ)) 1) ≤ U := by
    have h2 : min (sc x N) (sc y N / min (U ^ (3 / 2 : ℝ)) 1) ≤ sc x N := min_le_left _ _
    have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 10000)
    have h1 := gt_thr hN1 x hxe hT
    linarith
  have hw8 : 1 / (N : ℝ) ^ 8 ≤ 10000 * min (sc x N) (sc y N / min (U ^ (3 / 2 : ℝ)) 1) := by
    have hx8 := gt_inv8_le N hN1 x hx
    have hy8 := gt_inv8_le N hN1 y hy
    have hyy : sc y N ≤ sc y N / min (U ^ (3 / 2 : ℝ)) 1 := by
      rw [le_div_iff₀ hm0]
      nlinarith [mul_nonneg hsy.le (sub_nonneg.2 hm1)]
    have hmin8 : 1 / (N : ℝ) ^ 8 ≤ min (sc x N) (sc y N / min (U ^ (3 / 2 : ℝ)) 1) :=
      le_min hx8 (le_trans hy8 hyy)
    nlinarith
  have hlU : (u₂ - u₁) * U ≤ sc x N := (le_div_iff₀ hU0).1 hdiv
  have hmq := gt_width_mq hN1 x y hxy z u₁ (u₂ - u₁) U hU0 (sub_nonneg.2 hu₁₂) hlU
  exact gt_tube_count (by omega) φ t₀ Z O₀ O' hO C₁ Cb (10 ^ 13) hor u₁ u₂ _ U z hU5 hU0 hu₁
    hu₁₂ hu₂ hw0 hwU hw8 hz hmq

/-- Tube count for the short width `10000 * (sc (ehs+eds) / min 1 U)`. -/
lemma gt_tube_short {N : ℕ} (hN : 40 ≤ N) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (O₀ O' : Finset (Fin N)) (hO : O₀ ⊆ O') (C₁ Cb : ℝ) (hor : GtOracle N φ t₀ Z O₀ C₁ Cb)
    (U : ℝ) (hUge : sc eUm N ≤ U) (hU5 : U ≤ (N : ℝ) ^ 5) (hU0 : 0 < U)
    (hS : 10000 * sc (ehs + eds) N ≤ sc eUm N ^ 2) (u₁ u₂ : ℝ) (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂)
    (hu₂ : u₂ ≤ 3 * sc eH N) (hdiv : u₂ - u₁ ≤ sc ehs N / U) (z : Phase)
    (hz : ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7) :
    ((tubeCount φ t₀ Z (live O' fun _ => True) (Icc u₁ u₂)
      (10000 * (sc (ehs + eds) N / min 1 U)) U z).card : ℝ) ≤
      Real.exp 2 * (128 * (C₁ * 10 ^ 13)) + Cb * Real.log N + 2 := by
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsx : 0 < sc (ehs + eds) N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hm0 : 0 < min 1 U := lt_min zero_lt_one hU0
  have hm1 : min 1 U ≤ 1 := min_le_left _ _
  have hw0 : 0 < 10000 * (sc (ehs + eds) N / min 1 U) := mul_pos (by norm_num) (div_pos hsx hm0)
  have hwU : 10000 * (sc (ehs + eds) N / min 1 U) ≤ U := gt_short_B_le N hN1 U hUge hU0 hS
  have hw8 : 1 / (N : ℝ) ^ 8 ≤ 10000 * (sc (ehs + eds) N / min 1 U) := by
    have h8 := gt_inv8_le N hN1 (ehs + eds) (by norm_num [ehs, eds, eta])
    have hyy : sc (ehs + eds) N ≤ sc (ehs + eds) N / min 1 U := by
      rw [le_div_iff₀ hm0]
      nlinarith [mul_nonneg hsx.le (sub_nonneg.2 hm1)]
    nlinarith
  have hlU : (u₂ - u₁) * U ≤ sc ehs N := (le_div_iff₀ hU0).1 hdiv
  have hs : 1 + 3 * ehs + 2 * eds ≤ 0 := by norm_num [ehs, eds, eta]
  have hd : eds ≤ 0 := by norm_num [eds, eta]
  have hmq := gt_short_mq hN1 z u₁ (u₂ - u₁) U hU0 (sub_nonneg.2 hu₁₂) hlU hs hd
  exact gt_tube_count (by omega) φ t₀ Z O₀ O' hO C₁ Cb (10 ^ 13) hor u₁ u₂ _ U z hU5 hU0 hu₁
    hu₁₂ hu₂ hw0 hwU hw8 hz hmq

lemma gt_ball_box {N : ℕ} (hN : 40 ≤ N) (z : Phase) (u : ℝ) (hu0 : 0 ≤ u)
    (hu3 : u ≤ 3 * sc eH N) (hzN : ‖z‖ ≤ N) :
    GtBox N ⟨z, u, 0, 2 * (10 * logScale N * scD N), (N : ℝ) ^ 2⟩ := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨hL1, hLlog, hL2N⟩ := gt_L_facts N (by omega)
  obtain ⟨hsc0, hsc1, hsc2⟩ := gt_scD_facts N (by omega)
  have hz1 : ‖z.1‖ ≤ (N : ℝ) := le_trans (norm_fst_le z) hzN
  have hz2 : ‖z.2‖ ≤ (N : ℝ) := le_trans (norm_snd_le z) hzN
  have hN8 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ hN1 (by norm_num)
  have hNN8 : (N : ℝ) ≤ (N : ℝ) ^ 8 := by
    calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ hN1 (by norm_num)
  have hr : 0 ≤ 2 * (10 * logScale N * scD N) := by
    have : 0 ≤ 10 * logScale N * scD N := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hsc0.le
    linarith
  have hB2U : 2 * (10 * logScale N * scD N) ≤ (N : ℝ) ^ 2 := by
    have h1 : scD N ≤ 1 := hsc1
    have h2 : 2 * (10 * logScale N * scD N) ≤ 20 * logScale N := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ logScale N) (sub_nonneg.2 h1)]
    have h3 : 20 * logScale N ≤ 40 * (N : ℝ) := by linarith
    have h4 : 40 * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hN40 : (40 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    linarith
  have hBlow : 1 / (N : ℝ) ^ 8 ≤ 2 * (10 * logScale N * scD N) := by
    have h1 : 1 / (N : ℝ) ^ 8 ≤ 1 / (N : ℝ) := one_div_le_one_div_of_le hN0 hNN8
    have h2 : scD N ≤ 2 * (10 * logScale N * scD N) := by nlinarith
    linarith
  have hBpos : 0 < 2 * (10 * logScale N * scD N) := by
    have h := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 10) (by linarith : (0 : ℝ) < logScale N)) hsc0
    linarith
  refine ⟨?_, ?_, ⟨hu0, by norm_num, by linarith, hBpos, hB2U⟩, hBlow, ?_⟩
  · show ‖z.1‖ ≤ (N : ℝ) ^ 8
    linarith
  · show ‖z.2‖ ≤ (N : ℝ) ^ 8
    linarith
  · show (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 8
    exact hN8

lemma gg_fields {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (O₀ O' : Finset (Fin N)) (C₁ Cb : ℝ) (hC₁ : 0 ≤ C₁) (hCb : 0 ≤ Cb) (hN : 40 ≤ N)
    (hO : O₀ ⊆ O') (hor : GtOracle N φ t₀ Z O₀ C₁ Cb)
    (hsp : ∀ i, i ∉ O' → ‖(Z i).2‖ ≤ logScale N ^ 2 ∧ ‖Z i‖ ≤ N)
    (hT : (10000 : ℝ) ≤ (N : ℝ) ^ (eWr - eh0)) (hS : 10000 * sc (ehs + eds) N ≤ sc eUm N ^ 2)
    (hlip : ∀ u ∈ Icc 0 (3 * sc eH N), ∀ z z' : Phase,
      ‖ref φ t₀ u z - ref φ t₀ u z'‖ ≤ 2 * ‖z - z'‖) :
    gg_AllTests φ t₀ Z (Real.exp 2 * (128 * (C₁ * 10 ^ 13)) +
      Real.exp 2 * (128 * (C₁ * 8000)) + Cb + 2) O' := by
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hL1, hLlog, hL2N⟩ := gt_L_facts N hN2
  have hA := gt_A_nonneg hC₁
  have hA2 := gt_A2_nonneg hC₁
  have hC : 0 ≤ Real.exp 2 * (128 * (C₁ * 10 ^ 13)) + Real.exp 2 * (128 * (C₁ * 8000)) + Cb + 2 := by
    linarith
  refine ⟨fun i hi => hsp i hi, ?_, ?_, ?_, ?_⟩
  · intro u hu x
    rcases (ballCount φ t₀ Z (live O' fun _ => True) u (10 * logScale N * scD N) x).eq_empty_or_nonempty
      with he | ⟨i, hi⟩
    · rw [he, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hC (pow_nonneg (by linarith) 3)
    · have hiO : i ∉ O' := (live_true_mem O' i).1 (Finset.mem_filter.1 hi).1
      have hr : 0 ≤ 10 * logScale N * scD N :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (gt_scD_facts N hN1).1.le
      have hsub := gt_ball_sub φ t₀ Z O₀ O' hO hsp hN1 u hu.1 (hlip u hu) x _ hr i hi
      have hcard : ((ballCount φ t₀ Z (live O' fun _ => True) u (10 * logScale N * scD N) x).card : ℝ)
          ≤ ((Finset.univ.filter fun j => j ∉ O₀ ∧
              Z j ∈ gS φ t₀ ⟨Z i, u, 0, 2 * (10 * logScale N * scD N), (N : ℝ) ^ 2⟩ 16).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have hiN := hsp i hiO
      have hbox := gt_ball_box hN (Z i) u hu.1 hu.2 hiN.2
      have hmq := gt_ball_mq hN2 (Z i) u
      have hor' := hor _ hbox (8000 * logScale N ^ 3) hmq
      have e : Real.exp 2 * (128 * (C₁ * (8000 * logScale N ^ 3))) =
          Real.exp 2 * (128 * (C₁ * 8000)) * logScale N ^ 3 := by ring
      rw [e] at hor'
      have hfin := gt_fin_ball (Real.exp 2 * (128 * (C₁ * 10 ^ 13)))
        (Real.exp 2 * (128 * (C₁ * 8000))) Cb (Real.log N) (logScale N ^ 3) hA hA2 hCb
        (one_le_pow₀ hL1) (hLlog.trans (le_self_pow₀ hL1 (by norm_num)))
      linarith
  · intro e he l U hU5 u₁ hu₁ u₂ hu₂ hdiv z hz
    have hU0 : 0 < U := by
      have : 0 < sc e N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
      show 0 < 2 ^ l * sc e N
      exact mul_pos (by positivity) this
    have hUge : sc eWr N ≤ U := gt_U_ge N hN1 he l
    have hb := gt_tube_gen hN φ t₀ Z O₀ O' hO C₁ Cb hor eh0 eb U (by norm_num [eh0, eta])
      (by norm_num [eb, eta]) (by norm_num [eh0, eb, eta]) le_rfl hT hUge hU5 hU0 u₁ u₂ hu₁.1
      hu₂.1 hu₂.2 hdiv z hz
    have hfin := gt_fin_lin _ _ Cb (Real.log N) (logScale N) hA hA2 hCb hL1 hLlog
    unfold tubeWidth
    exact hb.trans hfin
  · intro α hα e he l U hU5 u₁ hu₁ u₂ hu₂ hdiv z hz
    obtain ⟨hα0, hαE⟩ := gt_alpha_range hα
    have hep : 0 ≤ eP := by norm_num [eP, eta]
    have hnum : EStar * eP ≤ 1 := by norm_num [EStar, eP, eta]
    have hαep : α * eP ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hαE hep) hnum
    have hαep0 : 0 ≤ α * eP := mul_nonneg hα0 hep
    have hU0 : 0 < U := by
      have : 0 < sc e N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
      show 0 < 2 ^ l * sc e N
      exact mul_pos (by positivity) this
    have hUge : sc eWr N ≤ U := gt_U_ge N hN1 he l
    have hx8 : (-2 : ℝ) ≤ eh0 := by norm_num [eh0, eta]
    have hy8 : (-8 : ℝ) ≤ eb := by norm_num [eb, eta]
    have hxy0 : 1 + eh0 + 2 * eb ≤ 0 := by norm_num [eh0, eb, eta]
    have hyep : 0 ≤ α / 2 * eP := mul_nonneg (by linarith) hep
    have hb := gt_tube_gen hN φ t₀ Z O₀ O' hO C₁ Cb hor (eh0 - α * eP) (eb + α / 2 * eP) U
      (by linarith) (by linarith) (by linarith) (by linarith) hT hUge hU5 hU0 u₁ u₂ hu₁.1
      hu₂.1 hu₂.2 hdiv z hz
    have hfin := gt_fin_lin _ _ Cb (Real.log N) (logScale N) hA hA2 hCb hL1 hLlog
    exact hb.trans hfin
  · intro l U hU5 u₁ hu₁ u₂ hu₂ hdiv z hz
    have hU0 : 0 < U := by
      have : 0 < sc eUm N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
      show 0 < 2 ^ l * sc eUm N
      exact mul_pos (by positivity) this
    have hUge : sc eUm N ≤ U := by
      show sc eUm N ≤ 2 ^ l * sc eUm N
      have : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
      have hp : 0 ≤ sc eUm N := by unfold sc; exact Real.rpow_nonneg hN0.le _
      nlinarith
    have hb := gt_tube_short hN φ t₀ Z O₀ O' hO C₁ Cb hor U hUge hU5 hU0 hS u₁ u₂ hu₁.1
      hu₂.1 hu₂.2 hdiv z hz
    have hfin := gt_fin_lin _ _ Cb (Real.log N) (logScale N) hA hA2 hCb hL1 hLlog
    exact hb.trans hfin

end ChaosF.Proofs
