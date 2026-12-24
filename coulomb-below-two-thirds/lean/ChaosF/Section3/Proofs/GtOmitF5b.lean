module

public import ChaosF.Section3.Proofs.GtOmitF3b
public import ChaosF.Section3.Proofs.GtOmitVel

/-! # Elementary bounds for the additional medium tests (`GtOmitF5b`)

The masses of the additional medium tests of width `K max(sc(eB lStar), sc(eb)/U)`: the mass
`gf_mass_add` (exponent `1 + eh0 + 2 eB lStar`) and the velocity mass `gf_vel_add` (exponent
`1 + eh0 + 2 eb`). Only exponent comparisons and the algebra of `gt_mq` are used; no large `N`. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 RepulsiveChaos

lemma gf_sc_pos {N : ℕ} (hN : 1 ≤ N) (a : ℝ) : 0 < sc a N := by
  unfold sc
  exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _

lemma gf_sc_le {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (h : a ≤ b) : sc a N ≤ sc b N := by
  unfold sc
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) h

lemma gf_sc_le_one {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (h : a ≤ 0) : sc a N ≤ 1 := by
  unfold sc
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) h

lemma gf_sc_mul {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) : sc a N * sc b N = sc (a + b) N := by
  unfold sc
  rw [Real.rpow_add (by exact_mod_cast (show 0 < N by omega))]

lemma gf_sc_pow (N : ℕ) (a : ℝ) (k : ℕ) : sc a N ^ k = sc (k * a) N := by
  unfold sc
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1; ring

/-- Exponent comparisons used in the additional medium tests (`eta = 10⁻⁶`). -/
lemma gf_nf1 : eB lStar ≤ eh0 := by
  simp only [eB, eb, lStar, eP, eh0, eta]; norm_num

lemma gf_nf2 : eb ≤ eB lStar := by
  simp only [eB, eb, lStar, eP, eta]; norm_num

lemma gf_nf3 : eb - eUm ≤ eh0 := by
  simp only [eb, eUm, eU, lStar, eP, eh0, eta]; norm_num

lemma gf_nf4 : 2 * eB lStar + 3 * eU ≤ 2 * eb := by
  simp only [eB, eb, eU, lStar, eP, eta]; norm_num

lemma gf_nf5 : eU ≤ 0 := by
  simp only [eU, eta]; norm_num

/-- The mass of an additional medium test: `B = K max(sc(eB lStar), sc(eb)/U)`. -/
lemma gf_mass_add {N : ℕ} (hN : 1 ≤ N) (K : ℝ) (hK : 0 < K) (z : Phase) (u₁ l U : ℝ)
    (hl : 0 ≤ l) (hU : 0 < U) (hUm : sc eUm N ≤ U) (hlU : l * U ≤ sc eh0 N) :
    (N : ℝ) * gt_mq ⟨z, u₁, l, K * max (sc (eB lStar) N) (sc eb N / U), U⟩ ≤
      2 * (1 + K) * K ^ 2 * (N : ℝ) ^ (1 + eh0 + 2 * eB lStar) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hXpos : 0 < sc (eB lStar) N := gf_sc_pos hN _
  have hebpos : 0 < sc eb N := gf_sc_pos hN _
  have hYpos : 0 < sc eb N / U := div_pos hebpos hU
  have hX_le : sc (eB lStar) N ≤ sc eh0 N := gf_sc_le hN gf_nf1
  have hY_le : sc eb N / U ≤ sc eh0 N := by
    have h1 : sc eb N / U ≤ sc eb N / sc eUm N :=
      div_le_div_of_nonneg_left hebpos.le (gf_sc_pos hN _) hUm
    have h2 : sc eb N / sc eUm N = sc (eb - eUm) N := by
      unfold sc; rw [Real.rpow_sub hN0]
    linarith [gf_sc_le hN gf_nf3]
  have hmax_pos : 0 < max (sc (eB lStar) N) (sc eb N / U) := lt_max_of_lt_left hXpos
  have hB_le : K * max (sc (eB lStar) N) (sc eb N / U) ≤ K * sc eh0 N :=
    mul_le_mul_of_nonneg_left (max_le hX_le hY_le) hK.le
  have hB_pos : 0 < K * max (sc (eB lStar) N) (sc eb N / U) := mul_pos hK hmax_pos
  have hmax2 : (max (sc (eB lStar) N) (sc eb N / U)) ^ 2 ≤
      sc (eB lStar) N ^ 2 + (sc eb N / U) ^ 2 := by
    rcases le_total (sc (eB lStar) N) (sc eb N / U) with h | h
    · rw [max_eq_right h]; nlinarith [pow_nonneg hXpos.le 2]
    · rw [max_eq_left h]; nlinarith [pow_nonneg hYpos.le 2]
  set X := sc (eB lStar) N with hXdef
  set Y := sc eb N / U with hYdef
  set s0 := sc eh0 N with hs0
  set m := min 1 U with hmdef
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm0 : 0 ≤ m := le_min zero_le_one hU.le
  have hYm : Y * m ≤ sc eb N := by
    rw [hYdef, div_mul_eq_mul_div, div_le_iff₀ hU]
    nlinarith [min_le_right 1 U, hebpos]
  have hYm2 : (Y * m) ^ 2 ≤ X ^ 2 := by
    have hXe : sc eb N ≤ X := gf_sc_le hN gf_nf2
    have h0 : 0 ≤ Y * m := mul_nonneg hYpos.le hm0
    have : (Y * m) ^ 2 ≤ (sc eb N) ^ 2 := pow_le_pow_left₀ h0 hYm 2
    nlinarith [pow_le_pow_left₀ hebpos.le hXe 2]
  have key1 : (max X Y) ^ 2 * m ^ 3 ≤ 2 * X ^ 2 := by
    have hm3 : m ^ 3 ≤ 1 := pow_le_one₀ hm0 hm1
    have h1 : (max X Y) ^ 2 * m ^ 3 ≤ (X ^ 2 + Y ^ 2) * m ^ 3 :=
      mul_le_mul_of_nonneg_right hmax2 (by positivity)
    have hY2 : Y ^ 2 * m ^ 3 ≤ X ^ 2 := by
      have e : Y ^ 2 * m ^ 3 = (Y * m) ^ 2 * m := by ring
      rw [e]
      calc (Y * m) ^ 2 * m ≤ (Y * m) ^ 2 * 1 := mul_le_mul_of_nonneg_left hm1 (by positivity)
        _ ≤ X ^ 2 := by linarith
    have hX2 : X ^ 2 * m ^ 3 ≤ X ^ 2 := by
      have := mul_le_mul_of_nonneg_left hm3 (sq_nonneg X); linarith
    nlinarith
  have hgt : gt_mq ⟨z, u₁, l, K * max X Y, U⟩ = (l * U + K * max X Y) * (K * max X Y) ^ 2 * m ^ 3 := by
    unfold gt_mq
    dsimp only
    rw [← gf_div_id (l * U) (K * max X Y) hB_pos.ne']
  rw [hgt]
  have hsum : l * U + K * max X Y ≤ (1 + K) * s0 := by nlinarith [hlU, hB_le]
  have hB2m3 : (K * max X Y) ^ 2 * m ^ 3 ≤ K ^ 2 * (2 * X ^ 2) := by
    have e : (K * max X Y) ^ 2 * m ^ 3 = K ^ 2 * ((max X Y) ^ 2 * m ^ 3) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left key1 (by positivity)
  have hfin : (l * U + K * max X Y) * (K * max X Y) ^ 2 * m ^ 3 ≤ (1 + K) * s0 * (K ^ 2 * (2 * X ^ 2)) := by
    have e : (l * U + K * max X Y) * (K * max X Y) ^ 2 * m ^ 3 =
        (l * U + K * max X Y) * ((K * max X Y) ^ 2 * m ^ 3) := by ring
    rw [e]
    have h0s : 0 ≤ (1 + K) * s0 := mul_nonneg (by linarith) (gf_sc_pos hN _).le
    exact mul_le_mul hsum hB2m3 (by positivity) h0s
  have hp := gf_pow3 hN eh0 (eB lStar)
  calc (N : ℝ) * ((l * U + K * max X Y) * (K * max X Y) ^ 2 * m ^ 3)
      ≤ (N : ℝ) * ((1 + K) * s0 * (K ^ 2 * (2 * X ^ 2))) := mul_le_mul_of_nonneg_left hfin hN0.le
    _ = 2 * (1 + K) * K ^ 2 * ((N : ℝ) * s0 * X ^ 2) := by ring
    _ = 2 * (1 + K) * K ^ 2 * (N : ℝ) ^ (1 + eh0 + 2 * eB lStar) := by rw [hp]

/-- The velocity mass of an additional medium test with `R ≤ c sc(eU)`, exponent `1 + eh0 + 2 eb`. -/
lemma gf_vel_add {N : ℕ} (hN : 1 ≤ N) (K : ℝ) (hK : 0 < K) (c : ℝ) (hc : 1 ≤ c) (l U R : ℝ)
    (hl : 0 ≤ l) (hU : 0 < U) (hUm : sc eUm N ≤ U) (hlU : l * U ≤ sc eh0 N) (hR : 0 ≤ R)
    (hRc : R ≤ c * sc eU N) :
    (N : ℝ) * ((l * U / (K * max (sc (eB lStar) N) (sc eb N / U)) + 1) *
      (K * max (sc (eB lStar) N) (sc eb N / U)) ^ 3 * (min (min 1 U) R) ^ 3) ≤
      (1 + K) * K ^ 2 * (c ^ 3 + c) * (N : ℝ) ^ (1 + eh0 + 2 * eb) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hXpos : 0 < sc (eB lStar) N := gf_sc_pos hN _
  have hebpos : 0 < sc eb N := gf_sc_pos hN _
  have hYpos : 0 < sc eb N / U := div_pos hebpos hU
  have hX_le : sc (eB lStar) N ≤ sc eh0 N := gf_sc_le hN gf_nf1
  have hY_le : sc eb N / U ≤ sc eh0 N := by
    have h1 : sc eb N / U ≤ sc eb N / sc eUm N :=
      div_le_div_of_nonneg_left hebpos.le (gf_sc_pos hN _) hUm
    have h2 : sc eb N / sc eUm N = sc (eb - eUm) N := by
      unfold sc; rw [Real.rpow_sub hN0]
    linarith [gf_sc_le hN gf_nf3]
  have hmax_pos : 0 < max (sc (eB lStar) N) (sc eb N / U) := lt_max_of_lt_left hXpos
  have hB_le : K * max (sc (eB lStar) N) (sc eb N / U) ≤ K * sc eh0 N :=
    mul_le_mul_of_nonneg_left (max_le hX_le hY_le) hK.le
  have hB_pos : 0 < K * max (sc (eB lStar) N) (sc eb N / U) := mul_pos hK hmax_pos
  have hmax2 : (max (sc (eB lStar) N) (sc eb N / U)) ^ 2 ≤
      sc (eB lStar) N ^ 2 + (sc eb N / U) ^ 2 := by
    rcases le_total (sc (eB lStar) N) (sc eb N / U) with h | h
    · rw [max_eq_right h]; nlinarith [pow_nonneg hXpos.le 2]
    · rw [max_eq_left h]; nlinarith [pow_nonneg hYpos.le 2]
  have hsc2 : ∀ a b : ℝ, sc a N ^ 2 * sc b N ^ 3 = sc (2 * a + 3 * b) N := by
    intro a b
    rw [gf_sc_pow N a 2, gf_sc_pow N b 3, gf_sc_mul hN]; norm_num
  have hsq : ∀ a : ℝ, sc a N ^ 2 = sc (2 * a) N := by
    intro a; rw [gf_sc_pow N a 2]; norm_num
  have hsc_eb2 : sc (2 * eb) N = sc eb N ^ 2 := (hsq eb).symm
  have hX2e : sc (2 * eB lStar + 3 * eU) N ≤ sc (2 * eb) N := gf_sc_le hN gf_nf4
  set X := sc (eB lStar) N with hXdef
  set Y := sc eb N / U with hYdef
  set s0 := sc eh0 N with hs0
  set m := min 1 U with hmdef
  set t := min (min 1 U) R with htdef
  set B := K * max X Y with hBdef
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm0 : 0 ≤ m := le_min zero_le_one hU.le
  have ht0 : 0 ≤ t := le_min hm0 hR
  have htm : t ≤ m := min_le_left _ _
  have htR : t ≤ R := min_le_right _ _
  have hceU : c * sc eU N ≤ c := by
    have := gf_sc_le_one hN gf_nf5
    nlinarith
  have htc : t ≤ c := htR.trans (hRc.trans hceU)
  have hYm : Y * m ≤ sc eb N := by
    rw [hYdef, div_mul_eq_mul_div, div_le_iff₀ hU]
    nlinarith [min_le_right 1 U, hebpos]
  have hYt2 : Y ^ 2 * t ^ 3 ≤ c * sc eb N ^ 2 := by
    have hYt : Y * t ≤ sc eb N := (mul_le_mul_of_nonneg_left htm hYpos.le).trans hYm
    have h0 : 0 ≤ Y * t := mul_nonneg hYpos.le ht0
    have e : Y ^ 2 * t ^ 3 = (Y * t) ^ 2 * t := by ring
    rw [e]
    calc (Y * t) ^ 2 * t ≤ (sc eb N) ^ 2 * c :=
          mul_le_mul (pow_le_pow_left₀ h0 hYt 2) htc ht0 (by positivity)
      _ = c * sc eb N ^ 2 := by ring
  have hX2t3 : X ^ 2 * t ^ 3 ≤ c ^ 3 * sc eb N ^ 2 := by
    have ht3 : t ^ 3 ≤ (c * sc eU N) ^ 3 := pow_le_pow_left₀ ht0 (htR.trans hRc) 3
    have e : X ^ 2 * (c * sc eU N) ^ 3 = c ^ 3 * (sc (eB lStar) N ^ 2 * sc eU N ^ 3) := by ring
    calc X ^ 2 * t ^ 3 ≤ X ^ 2 * (c * sc eU N) ^ 3 := mul_le_mul_of_nonneg_left ht3 (sq_nonneg _)
      _ = c ^ 3 * sc (2 * eB lStar + 3 * eU) N := by rw [e, hsc2]
      _ ≤ c ^ 3 * sc (2 * eb) N := mul_le_mul_of_nonneg_left hX2e (by positivity)
      _ = c ^ 3 * sc eb N ^ 2 := by rw [hsc_eb2]
  have hmax3 : (max X Y) ^ 2 * t ^ 3 ≤ (c ^ 3 + c) * sc eb N ^ 2 := by
    have h1 : (max X Y) ^ 2 * t ^ 3 ≤ (X ^ 2 + Y ^ 2) * t ^ 3 :=
      mul_le_mul_of_nonneg_right hmax2 (by positivity)
    have e : (X ^ 2 + Y ^ 2) * t ^ 3 = X ^ 2 * t ^ 3 + Y ^ 2 * t ^ 3 := by ring
    have hc2 : c * sc eb N ^ 2 ≤ c * sc eb N ^ 2 := le_rfl
    nlinarith [hX2t3, hYt2]
  have hgt : (l * U / B + 1) * B ^ 3 * t ^ 3 = (l * U + B) * B ^ 2 * t ^ 3 := by
    rw [← gf_div_id (l * U) B hB_pos.ne']
  have hsum : l * U + B ≤ (1 + K) * s0 := by nlinarith [hlU, hB_le]
  have hB2t3 : B ^ 2 * t ^ 3 ≤ K ^ 2 * ((c ^ 3 + c) * sc eb N ^ 2) := by
    have e : B ^ 2 * t ^ 3 = K ^ 2 * ((max X Y) ^ 2 * t ^ 3) := by rw [hBdef]; ring
    rw [e]; exact mul_le_mul_of_nonneg_left hmax3 (by positivity)
  have hfin : (l * U + B) * (B ^ 2 * t ^ 3) ≤ (1 + K) * s0 * (K ^ 2 * ((c ^ 3 + c) * sc eb N ^ 2)) := by
    have h0s : 0 ≤ (1 + K) * s0 := mul_nonneg (by linarith) (gf_sc_pos hN _).le
    have hBt0 : 0 ≤ B ^ 2 * t ^ 3 := by positivity
    exact mul_le_mul hsum hB2t3 hBt0 h0s
  have hp := gf_pow3 hN eh0 eb
  calc (N : ℝ) * ((l * U / B + 1) * B ^ 3 * t ^ 3)
      = (N : ℝ) * ((l * U + B) * (B ^ 2 * t ^ 3)) := by rw [hgt]; ring
    _ ≤ (N : ℝ) * ((1 + K) * s0 * (K ^ 2 * ((c ^ 3 + c) * sc eb N ^ 2))) :=
        mul_le_mul_of_nonneg_left hfin hN0.le
    _ = (1 + K) * K ^ 2 * (c ^ 3 + c) * ((N : ℝ) * s0 * sc eb N ^ 2) := by ring
    _ = (1 + K) * K ^ 2 * (c ^ 3 + c) * (N : ℝ) ^ (1 + eh0 + 2 * eb) := by rw [hp]

/-- The additional medium width is at most `K sc(eh0)` (for `U ≥ sc(eUm)`). -/
lemma gf_B_le_add {N : ℕ} (hN : 1 ≤ N) (K : ℝ) (hK : 0 < K) (U : ℝ) (hU : 0 < U)
    (hUm : sc eUm N ≤ U) :
    K * max (sc (eB lStar) N) (sc eb N / U) ≤ K * sc eh0 N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hebpos : 0 < sc eb N := gf_sc_pos hN _
  have hX_le : sc (eB lStar) N ≤ sc eh0 N := gf_sc_le hN gf_nf1
  have hY_le : sc eb N / U ≤ sc eh0 N := by
    have h1 : sc eb N / U ≤ sc eb N / sc eUm N :=
      div_le_div_of_nonneg_left hebpos.le (gf_sc_pos hN _) hUm
    have h2 : sc eb N / sc eUm N = sc (eb - eUm) N := by
      unfold sc; rw [Real.rpow_sub hN0]
    linarith [gf_sc_le hN gf_nf3]
  exact mul_le_mul_of_nonneg_left (max_le hX_le hY_le) hK.le

/-- The additional medium width is at most the velocity radius `U` (for `N` large). -/
lemma gf_B_le_U {N : ℕ} (hN : 1 ≤ N) (K : ℝ) (hK : 0 < K) (U : ℝ) (hU : 0 < U)
    (hUm : sc eUm N ≤ U) (hS4 : K * sc (eB lStar) N ≤ sc eUm N) (hS5 : K * sc eb N ≤ sc (2 * eUm) N) :
    K * max (sc (eB lStar) N) (sc eb N / U) ≤ U := by
  have hsq : sc (2 * eUm) N ≤ U ^ 2 := by
    have h := pow_le_pow_left₀ (gf_sc_pos hN eUm).le hUm 2
    rw [gf_sc_pow N eUm 2] at h
    have e : ((2 : ℕ) : ℝ) * eUm = 2 * eUm := by norm_num
    rw [e] at h
    exact h
  rw [mul_max_of_nonneg _ _ hK.le]
  refine max_le (hS4.trans hUm) ?_
  have hY : K * (sc eb N / U) ≤ U := by
    rw [← mul_div_assoc, div_le_iff₀ hU]
    nlinarith [hS5, hsq]
  exact hY


/-- A scale is bounded below by `N^{-8}` in the form `1/N^8 ≤ K sc(y)`, for `y > -8`. -/
lemma gf_lb (K y : ℝ) (hK : 0 < K) (hy : -8 < y) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → 1 / (N : ℝ) ^ 8 ≤ K * sc y N := by
  obtain ⟨N₀, h⟩ := gd_pow_eventually 0 (y + 8) (1 / K) (by linarith)
  refine ⟨N₀, fun N h1 h2 => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h' : 1 / K ≤ (N : ℝ) ^ ((y + 8) - 0) := h N h1
  have h8 : (N : ℝ) ^ (8 : ℝ) = (N : ℝ) ^ (8 : ℕ) := by exact_mod_cast Real.rpow_natCast (N : ℝ) 8
  rw [sub_zero, Real.rpow_add hN0, h8] at h'
  rw [div_le_iff₀ hK] at h'
  unfold sc
  rw [div_le_iff₀ (by positivity)]
  nlinarith [h']

lemma gf_sc_mul_le (a b K c : ℝ) (hab : a < b) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → K * sc a N ≤ c * sc b N := by
  obtain ⟨N₀, h⟩ := gd_sc_mul a b (K / c) hab
  exact ⟨N₀, fun N h1 h2 => by
    calc K * sc a N = c * (K / c * sc a N) := by field_simp
      _ ≤ c * sc b N := mul_le_mul_of_nonneg_left (h N h1 h2) hc.le⟩

lemma gf_pow8 (c : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c ≤ (N : ℝ) ^ 8 := by
  obtain ⟨N₀, h⟩ := gd_pow_eventually 0 8 c (by norm_num)
  refine ⟨N₀, fun N hN => ?_⟩
  have h' := h N hN
  have e : ((8 : ℝ) - 0) = ((8 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_natCast] at h'
  exact h'

lemma gf_logScale_sq {N : ℕ} (hN : 2 ≤ N) : logScale N ^ 2 ≤ (N : ℝ) ^ 8 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have e : logScale N = Real.log (2 * (N : ℝ)) := rfl
  have h0 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have h1 : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * (N : ℝ) by linarith); linarith
  have h2 : 2 * (N : ℝ) ≤ (N : ℝ) ^ 4 := by
    have hq : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have e4 : (N : ℝ) ^ 4 = (N : ℝ) ^ 2 * (N : ℝ) ^ 2 := by ring
    nlinarith
  rw [e]
  have h3 : Real.log (2 * (N : ℝ)) ^ 2 ≤ ((N : ℝ) ^ 4) ^ 2 :=
    pow_le_pow_left₀ h0 (h1.trans h2) 2
  calc Real.log (2 * (N : ℝ)) ^ 2 ≤ ((N : ℝ) ^ 4) ^ 2 := h3
    _ = (N : ℝ) ^ 8 := by ring

/-- The lower bound of the tube width `10⁴ tubeWidth(N^y, U)` by `N^{-8}`. -/
lemma gf_tw_lb {N : ℕ} (hN : 1 ≤ N) (y U : ℝ) (hU : 0 < U) (h1 : 1 / (N : ℝ) ^ 8 ≤ sc eh0 N)
    (h2 : 1 / (N : ℝ) ^ 8 ≤ sc y N) : 1 / (N : ℝ) ^ 8 ≤ 10000 * tubeWidth N (sc y N) U := by
  have hm : 0 < min (U ^ (3 / 2 : ℝ)) 1 := lt_min (Real.rpow_pos_of_pos hU _) zero_lt_one
  have hm1 : min (U ^ (3 / 2 : ℝ)) 1 ≤ 1 := min_le_right _ _
  have h3 : sc y N ≤ sc y N / min (U ^ (3 / 2 : ℝ)) 1 := by
    rw [le_div_iff₀ hm]; nlinarith [gf_sc_pos hN y]
  have h4 : 1 / (N : ℝ) ^ 8 ≤ tubeWidth N (sc y N) U := le_min h1 (h2.trans h3)
  have h5 : 0 ≤ 1 / (N : ℝ) ^ 8 := by positivity
  unfold tubeWidth at *
  linarith

lemma gf_mid_lb {N : ℕ} (hN : 1 ≤ N) (U : ℝ) (hU : 0 < U) (h1 : 1 / (N : ℝ) ^ 8 ≤ sc ehe N)
    (h2 : 1 / (N : ℝ) ^ 8 ≤ sc (eB aStar) N) : 1 / (N : ℝ) ^ 8 ≤ midWidth N U := by
  unfold midWidth
  refine le_min h1 ?_
  have hm : 0 < min 1 (U ^ (3 / 2 : ℝ)) := lt_min zero_lt_one (Real.rpow_pos_of_pos hU _)
  have : 0 ≤ sc (eb + aStar / 2 * eP) N / min 1 (U ^ (3 / 2 : ℝ)) :=
    div_nonneg (gf_sc_pos hN _).le hm.le
  linarith

/-- The side conditions of the omitted fields, all for `N` large (constants `K`, `c`). -/
lemma gf_side_all (K c : ℝ) (hK : 0 < K) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      7 ≤ N ∧ 10000 * sc eh0 N ≤ sc eWr N ∧ 10000 * sc ehe N ≤ sc eWr N ∧
      10000 * sc ehe N ≤ c * sc eU N ∧ K * sc (eB lStar) N ≤ sc eUm N ∧
      K * sc eb N ≤ sc (2 * eUm) N ∧ K * sc eh0 N ≤ c * sc eU N ∧
      40 * sc (eB aStar) N ≤ c * sc eU N ∧ c ≤ (N : ℝ) ^ 8 ∧
      1 / (N : ℝ) ^ 8 ≤ sc eh0 N ∧ 1 / (N : ℝ) ^ 8 ≤ sc ebs N ∧ 1 / (N : ℝ) ^ 8 ≤ sc (eB lStar) N ∧
      1 / (N : ℝ) ^ 8 ≤ sc ehe N ∧ 1 / (N : ℝ) ^ 8 ≤ sc (eB aStar) N ∧
      1 / (N : ℝ) ^ 8 ≤ K * sc (eB lStar) N ∧ 1 / (N : ℝ) ^ 8 ≤ 40 * sc ebs N ∧
      1 / (N : ℝ) ^ 8 ≤ 40 * sc (eB aStar) N := by
  obtain ⟨a1, p1⟩ := gd_sc_mul eh0 eWr 10000 (by norm_num [eh0, eWr, eta])
  obtain ⟨a2, p2⟩ := gd_sc_mul ehe eWr 10000 (by norm_num [ehe, eh0, aStar, eP, eWr, eta])
  obtain ⟨a3, p3⟩ := gf_sc_mul_le ehe eU 10000 c (by norm_num [ehe, eh0, aStar, eP, eU, eta]) hc
  obtain ⟨a4, p4⟩ := gd_sc_mul (eB lStar) eUm K (by norm_num [eB, eb, lStar, eP, eUm, eU, eta])
  obtain ⟨a5, p5⟩ := gd_sc_mul eb (2 * eUm) K (by norm_num [eb, eUm, eU, lStar, eP, eta])
  obtain ⟨a6, p6⟩ := gf_sc_mul_le eh0 eU K c (by norm_num [eh0, eU, eta]) hc
  obtain ⟨a7, p7⟩ := gf_sc_mul_le (eB aStar) eU 40 c
    (by norm_num [eB, eb, aStar, eP, eU, eta]) hc
  obtain ⟨a8, p8⟩ := gf_pow8 c
  obtain ⟨a9, q9⟩ := gf_lb 1 eh0 one_pos (by norm_num [eh0, eta])
  obtain ⟨a10, q10⟩ := gf_lb 1 ebs one_pos (by norm_num [ebs, eta])
  obtain ⟨a11, q11⟩ := gf_lb 1 (eB lStar) one_pos (by norm_num [eB, eb, lStar, eP, eta])
  obtain ⟨a12, q12⟩ := gf_lb 1 ehe one_pos (by norm_num [ehe, eh0, aStar, eP, eta])
  obtain ⟨a13, q13⟩ := gf_lb 1 (eB aStar) one_pos (by norm_num [eB, eb, aStar, eP, eta])
  obtain ⟨a14, q14⟩ := gf_lb K (eB lStar) hK (by norm_num [eB, eb, lStar, eP, eta])
  obtain ⟨a15, q15⟩ := gf_lb 40 ebs (by norm_num) (by norm_num [ebs, eta])
  obtain ⟨a16, q16⟩ := gf_lb 40 (eB aStar) (by norm_num) (by norm_num [eB, eb, aStar, eP, eta])
  refine ⟨a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + 7,
    fun N hN => ?_⟩
  have e1 := p1 N (by omega) (by omega)
  have e2 := p2 N (by omega) (by omega)
  have e3 := p3 N (by omega) (by omega)
  have e4 := p4 N (by omega) (by omega)
  have e5 := p5 N (by omega) (by omega)
  have e6 := p6 N (by omega) (by omega)
  have e7 := p7 N (by omega) (by omega)
  have e8 := p8 N (by omega)
  have f9 := q9 N (by omega) (by omega)
  have f10 := q10 N (by omega) (by omega)
  have f11 := q11 N (by omega) (by omega)
  have f12 := q12 N (by omega) (by omega)
  have f13 := q13 N (by omega) (by omega)
  have f14 := q14 N (by omega) (by omega)
  have f15 := q15 N (by omega) (by omega)
  have f16 := q16 N (by omega) (by omega)
  simp only [one_mul] at f9 f10 f11 f12 f13
  exact ⟨by omega, e1, e2, e3, e4, e5, e6, e7, e8, f9, f10, f11, f12, f13, f14, f15, f16⟩

end ChaosF.Proofs
