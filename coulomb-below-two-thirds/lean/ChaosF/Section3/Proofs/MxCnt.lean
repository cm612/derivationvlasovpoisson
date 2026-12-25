module

public import ChaosF.Section3.MixedDefs
public import ChaosF.Section3.Proofs.MxG1A
public import ChaosF.Section3.Proofs.MxG1B

/-! # Part F, Section 3: counting lemmas of `mixed_impulse` (FILE MxCnt, prefix `mx_`)

The class-dependent widths `mx_hh`, `mx_bcl`, `mx_A0` of STATUS 8 and `mx_width N κ U = min (hh) (A0 + bb / min 1 U^{3/2})`.
Statements `mx_c0` (backward reference), `mx_c1` (one dyadic level), `mx_c2` (all speeds), `mx_c3` (the speed weight
against the width), `mx_c4` (position error against the width). -/

@[expose] public section

namespace ChaosF

namespace Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- Height of the test for the class `κ`. -/
noncomputable def mx_hh (N : ℕ) : Cls → ℝ
  | .primary => sc (eh0 - 2 * cStar * eP) N
  | _ => sc (eh0 - aStar * eP) N

/-- Impulse exponent of the test for the class `κ`. -/
noncomputable def mx_bcl (N : ℕ) : Cls → ℝ
  | .primary => sc (eb + cStar * eP) N
  | .medium => sc (eb + aStar / 2 * eP) N
  | .secondary => sc ebs N

/-- Additional constant term of the test (medium labels only). -/
noncomputable def mx_A0 (N : ℕ) : Cls → ℝ
  | .medium => sc (eB aStar) N
  | _ => 0

/-- Width of the test of the class `κ` at the speed scale `U`. -/
noncomputable def mx_width (N : ℕ) (κ : Cls) (U : ℝ) : ℝ :=
  min (mx_hh N κ) (mx_A0 N κ + mx_bcl N κ / min 1 (U ^ (3 / 2 : ℝ)))

/-- `sc` is a positive power of `N` (`N ≥ 1`). -/
lemma mx_sc_pos (e : ℝ) (N : ℕ) (hN : (0 : ℝ) < N) : 0 < sc e N := Real.rpow_pos_of_pos hN e

lemma mx_sc_nonneg (e : ℝ) (N : ℕ) : 0 ≤ sc e N := Real.rpow_nonneg (Nat.cast_nonneg N) e

lemma mx_sc_add (e f : ℝ) (N : ℕ) (hN : (0 : ℝ) < N) : sc e N * sc f N = sc (e + f) N := by
  unfold sc; rw [Real.rpow_add hN]

lemma mx_sc_sub (e f : ℝ) (N : ℕ) (hN : (0 : ℝ) < N) : sc (e - f) N = sc e N / sc f N := by
  unfold sc; rw [Real.rpow_sub hN]

lemma mx_pow_sc (e r : ℝ) (N : ℕ) : (sc e N) ^ r = sc (e * r) N := by
  unfold sc; rw [← Real.rpow_mul (Nat.cast_nonneg N)]

lemma mx_div_ge {x m : ℝ} (hx : 0 ≤ x) (hm0 : 0 < m) (hm1 : m ≤ 1) : x ≤ x / m := by
  rw [le_div_iff₀ hm0]; exact mul_le_of_le_one_right hx hm1

/-- Absorption of a constant into a power gap. -/
lemma mx_absorb (C a b : ℝ) (hab : a < b) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → C * sc a N ≤ sc b N := by
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop C)
  refine ⟨⌈max x₀ 1⌉₊, fun N hN => ?_⟩
  have hc : max x₀ 1 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hNx : x₀ ≤ (N : ℝ) := le_trans (le_max_left _ _) hc
  have hN1 : (1 : ℝ) ≤ N := le_trans (le_max_right _ _) hc
  have hpos : (0 : ℝ) < N := by linarith
  have h1 : C ≤ (N : ℝ) ^ (b - a) := hx₀ _ hNx
  have h2 : sc b N = (N : ℝ) ^ (b - a) * sc a N := by
    unfold sc; rw [← Real.rpow_add hpos, sub_add_cancel]
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (mx_sc_nonneg a N)

/-- The power `N^a` of the speed weight: one-line absorption for the class data. -/
lemma mx_c3_one (h b : ℝ) (hlt : h + eW * (3 / 2) < b) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 100 * sc h N * (sc eW N) ^ (3 / 2 : ℝ) ≤ sc b N := by
  obtain ⟨N₁, hN₁⟩ := mx_absorb 100 (h + eW * (3 / 2)) b hlt
  refine ⟨max N₁ 1, fun N hN => ?_⟩
  have hA : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hB : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [mx_pow_sc, mul_assoc, mx_sc_add h _ N hpos]
  exact hN₁ N hA

/-- The pointwise speed-weight bound, for the classes: the constant of `mx_pw_upper` is `40`. -/
theorem mx_pw_upper40 (hh A0 bb W U : ℝ) (v : Pos) (hh0 : 0 < hh) (hA : 0 ≤ A0) (hb : 0 < bb) (hW : 0 < W)
    (hU : 0 < U) (hUr : U / 2 ≤ ‖v‖) (_hUr2 : ‖v‖ ≤ 2 * U) :
    mx_pw hh A0 bb W v ≤ 40 * min hh (A0 + bb / min 1 (U ^ ((3 : ℝ) / 2))) := by
  have hu : 0 < min 1 U := lt_min one_pos hU
  have hp0 : 0 < min 1 (U ^ ((3 : ℝ) / 2)) := lt_min one_pos (Real.rpow_pos_of_pos hU _)
  have hu1 : min 1 U ≤ 1 := min_le_left _ _
  have hur : min 1 U ≤ 2 * ‖v‖ := le_trans (min_le_right _ _) (by linarith)
  have hq : (1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2) ≤ 5 / (min 1 U) ^ 2 := by
    have hT : 0 < W ^ 2 + ‖v‖ ^ 2 := by positivity
    rw [div_le_div_iff₀ hT (by positivity)]
    have h1 : (min 1 U) ^ 2 ≤ (2 * ‖v‖) ^ 2 := pow_le_pow_left₀ hu.le hur 2
    have h2 : (min 1 U) ^ 2 * ‖v‖ ^ 2 ≤ 1 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ hu.le hu1) (sq_nonneg _)
    nlinarith [sq_nonneg W]
  have hpu : min 1 (U ^ ((3 : ℝ) / 2)) ≤ (min 1 U) ^ ((3 : ℝ) / 2) := by
    rcases le_total U 1 with h | h
    · rw [min_eq_right h]
      exact min_le_right _ _
    · rw [min_eq_left h, Real.one_rpow]
      exact min_le_left _ _
  have hg : ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4) ≤ 5 / min 1 (U ^ ((3 : ℝ) / 2)) := by
    calc ((1 + ‖v‖ ^ 2) / (W ^ 2 + ‖v‖ ^ 2)) ^ ((3 : ℝ) / 4)
        ≤ (5 / (min 1 U) ^ 2) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hq (by norm_num)
      _ = 5 ^ ((3 : ℝ) / 4) / ((min 1 U) ^ 2) ^ ((3 : ℝ) / 4) :=
          Real.div_rpow (by norm_num) (by positivity) _
      _ = 5 ^ ((3 : ℝ) / 4) / (min 1 U) ^ ((3 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
          norm_num
      _ ≤ 5 / (min 1 U) ^ ((3 : ℝ) / 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          calc (5 : ℝ) ^ ((3 : ℝ) / 4) ≤ 5 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 5 := Real.rpow_one 5
      _ ≤ 5 / min 1 (U ^ ((3 : ℝ) / 2)) :=
          div_le_div_of_nonneg_left (by norm_num) hp0 hpu
  have hX := mul_le_mul_of_nonneg_left hg hb.le
  have hpw := mx_pw_le_X hh A0 bb W hh0 hA hb hW v
  have hY : mx_pw hh A0 bb W v ≤ 20 * (A0 + bb / min 1 (U ^ ((3 : ℝ) / 2))) := by
    have e : bb * (5 / min 1 (U ^ ((3 : ℝ) / 2))) = 5 * (bb / min 1 (U ^ ((3 : ℝ) / 2))) := by ring
    nlinarith
  have hhh : mx_pw hh A0 bb W v ≤ 4 * hh := mx_pw_le_hh hh0 hA hb hW v
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 40)]
  have hY0 : 0 ≤ A0 + bb / min 1 (U ^ ((3 : ℝ) / 2)) := by positivity
  exact le_min (by linarith) (by linarith)

/-- The speed weight against the width, for one class (`N ≥ 1`). -/
lemma mx_c3_pt (N : ℕ) (hN : 1 ≤ N) (κ : Cls)
    (h1 : 100 * mx_hh N κ * (sc eW N) ^ (3 / 2 : ℝ) ≤ mx_bcl N κ) :
    ∀ v : Pos, 2 * mx_pw (mx_hh N κ) (mx_A0 N κ) (mx_bcl N κ) (sc eW N) v ≤
      100 * mx_width N κ (max (sc eWr N) ‖v‖) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  have hhp : 0 < mx_hh N κ := by cases κ <;> exact mx_sc_pos _ N hNp
  have hbp : 0 < mx_bcl N κ := by cases κ <;> exact mx_sc_pos _ N hNp
  have hA0 : 0 ≤ mx_A0 N κ := by cases κ <;> first | exact mx_sc_nonneg _ N | exact le_rfl
  have hW : 0 < sc eW N := mx_sc_pos _ N hNp
  have hs0 : 0 < sc eWr N := mx_sc_pos _ N hNp
  intro v
  have hwle : mx_pw (mx_hh N κ) (mx_A0 N κ) (mx_bcl N κ) (sc eW N) v ≤ 4 * mx_hh N κ :=
    mx_pw_le_hh hhp hA0 hbp hW v
  rcases le_total (sc eWr N) ‖v‖ with hs | hs
  · rw [max_eq_right hs]
    have hUpos : 0 < ‖v‖ := lt_of_lt_of_le hs0 hs
    have hpu := mx_pw_upper40 (mx_hh N κ) (mx_A0 N κ) (mx_bcl N κ) (sc eW N) ‖v‖ v hhp hA0 hbp hW hUpos
      (by linarith [norm_nonneg v]) (by linarith [norm_nonneg v])
    have hpu' : mx_pw (mx_hh N κ) (mx_A0 N κ) (mx_bcl N κ) (sc eW N) v ≤ 40 * mx_width N κ ‖v‖ := hpu
    have hw0 : 0 ≤ mx_width N κ ‖v‖ := by
      unfold mx_width
      exact le_min hhp.le (add_nonneg hA0
        (div_nonneg hbp.le (le_min zero_le_one (Real.rpow_nonneg (norm_nonneg v) _))))
    linarith
  · rw [max_eq_left hs]
    have hsW : sc eWr N ≤ sc eW N := by
      unfold sc; exact Real.rpow_le_rpow_of_exponent_le hNr (by unfold eWr eW eta; norm_num)
    have hmpos : 0 < min 1 (sc eWr N ^ (3 / 2 : ℝ)) := lt_min one_pos (Real.rpow_pos_of_pos hs0 _)
    have hmW : min 1 (sc eWr N ^ (3 / 2 : ℝ)) ≤ sc eW N ^ (3 / 2 : ℝ) :=
      le_trans (min_le_right _ _) (Real.rpow_le_rpow hs0.le hsW (by norm_num))
    have hbW : 100 * mx_hh N κ ≤ mx_bcl N κ / sc eW N ^ (3 / 2 : ℝ) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos hW _)).2 h1
    have hdivge : mx_bcl N κ / sc eW N ^ (3 / 2 : ℝ) ≤ mx_bcl N κ / min 1 (sc eWr N ^ (3 / 2 : ℝ)) :=
      div_le_div_of_nonneg_left hbp.le hmpos hmW
    have hwid : mx_hh N κ ≤ mx_width N κ (sc eWr N) := by
      unfold mx_width
      apply le_min le_rfl
      have := le_trans hbW hdivge
      nlinarith
    linarith

/-- c3: the speed weight `mx_pw` is at most `100` times the width, and the separation condition holds. -/
theorem mx_c3 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ κ : Cls,
    100 * mx_hh N κ * (sc eW N) ^ (3 / 2 : ℝ) ≤ mx_bcl N κ ∧
    ∀ v : Pos, 2 * mx_pw (mx_hh N κ) (mx_A0 N κ) (mx_bcl N κ) (sc eW N) v ≤
      100 * mx_width N κ (max (sc eWr N) ‖v‖) := by
  obtain ⟨M1, h1⟩ := mx_c3_one (eh0 - 2 * cStar * eP) (eb + cStar * eP)
    (by norm_num [eh0, eP, cStar, eW, eb, eta])
  obtain ⟨M2, h2⟩ := mx_c3_one (eh0 - aStar * eP) (eb + aStar / 2 * eP)
    (by norm_num [eh0, eP, aStar, eW, eb, eta])
  obtain ⟨M3, h3⟩ := mx_c3_one (eh0 - aStar * eP) ebs
    (by norm_num [eh0, eP, aStar, eW, ebs, eta])
  refine ⟨max (max (max M1 M2) M3) 1, fun N hN κ => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hM1 : M1 ≤ N := by omega
  have hM2 : M2 ≤ N := by omega
  have hM3 : M3 ≤ N := by omega
  cases κ
  · exact ⟨h1 N hM1, mx_c3_pt N hN1 .primary (h1 N hM1)⟩
  · exact ⟨h2 N hM2, mx_c3_pt N hN1 .medium (h2 N hM2)⟩
  · exact ⟨h3 N hM3, mx_c3_pt N hN1 .secondary (h3 N hM3)⟩

/-- c4: the position error `2 sc eH guard` is below the width. -/
theorem mx_c4 : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (∀ U : ℝ, 0 < U → 2 * sc eH N * guard N .medium ≤ mx_width N .medium U) ∧
    (∀ U : ℝ, 0 < U → 2 * sc eH N * guard N .secondary ≤ mx_width N .secondary U) ∧
    (∀ U : ℝ, 0 < U → U ≤ (N : ℝ) ^ (1 / 100000 : ℝ) * sc (-(v2 EStar) * eP) N →
      2 * sc eH N * guard N .primary ≤ mx_width N .primary U) := by
  have hv2 : v2 EStar = 7188 / 10000 := by norm_num [v2, affineLevel, cStar, EStar]
  obtain ⟨M1, hM1⟩ := mx_absorb 8 (eH + eD aStar) (eh0 - aStar * eP)
    (by norm_num [eH, eD, ed0, eP, eta, aStar, eh0])
  obtain ⟨M2, hM2⟩ := mx_absorb 8 (eH + eD aStar) (eB aStar)
    (by norm_num [eH, eD, ed0, eP, eta, aStar, eB, eb])
  obtain ⟨S1, hS1⟩ := mx_absorb 2 (eH + eds) (eh0 - aStar * eP)
    (by norm_num [eH, eds, eP, eta, aStar, eh0])
  obtain ⟨S2, hS2⟩ := mx_absorb 2 (eH + eds) ebs
    (by norm_num [eH, eds, eP, eta, ebs])
  obtain ⟨P1, hP1⟩ := mx_absorb 8 (eH + eD EStar) (eh0 - 2 * cStar * eP)
    (by norm_num [eH, eD, ed0, eP, eta, EStar, eh0, cStar])
  obtain ⟨P2, hP2⟩ := mx_absorb 8 (eH + eD EStar)
    ((eb + cStar * eP) - (1 / 100000 + -(v2 EStar) * eP) * (3 / 2))
    (by rw [hv2]; norm_num [eH, eD, ed0, eP, eta, EStar, eb, cStar])
  refine ⟨max (max (max (max M1 M2) (max S1 S2)) (max P1 P2)) 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hM1' : M1 ≤ N := by omega
  have hM2' : M2 ≤ N := by omega
  have hS1' : S1 ≤ N := by omega
  have hS2' : S2 ≤ N := by omega
  have hP1' : P1 ≤ N := by omega
  have hP2' : P2 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNp : (0 : ℝ) < N := by linarith
  refine ⟨fun U hU => ?_, fun U hU => ?_, fun U hU hUle => ?_⟩
  · have hmpos : 0 < min 1 (U ^ (3 / 2 : ℝ)) := lt_min one_pos (Real.rpow_pos_of_pos hU _)
    have hK : 2 * sc eH N * guard N .medium = 8 * sc (eH + eD aStar) N := by
      show 2 * sc eH N * (4 * sc (eD aStar) N) = 8 * sc (eH + eD aStar) N
      rw [← mx_sc_add eH (eD aStar) N hNp]; ring
    rw [hK]
    show 8 * sc (eH + eD aStar) N ≤ min (sc (eh0 - aStar * eP) N)
      (sc (eB aStar) N + sc (eb + aStar / 2 * eP) N / min 1 (U ^ (3 / 2 : ℝ)))
    exact le_min (hM1 N hM1') (le_trans (hM2 N hM2')
      (le_add_of_nonneg_right (div_nonneg (mx_sc_nonneg _ N) hmpos.le)))
  · have hmpos : 0 < min 1 (U ^ (3 / 2 : ℝ)) := lt_min one_pos (Real.rpow_pos_of_pos hU _)
    have hK : 2 * sc eH N * guard N .secondary = 2 * sc (eH + eds) N := by
      show 2 * sc eH N * sc eds N = 2 * sc (eH + eds) N
      rw [← mx_sc_add eH eds N hNp]; ring
    rw [hK]
    have hdiv : sc ebs N ≤ sc ebs N / min 1 (U ^ (3 / 2 : ℝ)) :=
      mx_div_ge (mx_sc_nonneg _ N) hmpos (min_le_left _ _)
    show 2 * sc (eH + eds) N ≤ min (sc (eh0 - aStar * eP) N) (0 + sc ebs N / min 1 (U ^ (3 / 2 : ℝ)))
    rw [zero_add]
    exact le_min (hS1 N hS1') (le_trans (hS2 N hS2') hdiv)
  · have hU3 : U ^ (3 / 2 : ℝ) ≤ sc ((1 / 100000 + -(v2 EStar) * eP) * (3 / 2)) N := by
      have hxu : U ≤ sc (1 / 100000 + -(v2 EStar) * eP) N := by
        rw [← mx_sc_add _ _ N hNp]; exact hUle
      calc U ^ (3 / 2 : ℝ) ≤ (sc (1 / 100000 + -(v2 EStar) * eP) N) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hU.le hxu (by norm_num)
        _ = sc ((1 / 100000 + -(v2 EStar) * eP) * (3 / 2)) N := mx_pow_sc _ _ _
    have hmpos : 0 < min 1 (U ^ (3 / 2 : ℝ)) := lt_min one_pos (Real.rpow_pos_of_pos hU _)
    have hmin1 : min 1 (U ^ (3 / 2 : ℝ)) ≤ sc ((1 / 100000 + -(v2 EStar) * eP) * (3 / 2)) N :=
      le_trans (min_le_right _ _) hU3
    have hdiv : sc ((eb + cStar * eP) - (1 / 100000 + -(v2 EStar) * eP) * (3 / 2)) N ≤
        sc (eb + cStar * eP) N / min 1 (U ^ (3 / 2 : ℝ)) := by
      rw [mx_sc_sub _ _ N hNp]
      exact div_le_div_of_nonneg_left (mx_sc_nonneg _ N) hmpos hmin1
    have hK : 2 * sc eH N * guard N .primary = 8 * sc (eH + eD EStar) N := by
      show 2 * sc eH N * (4 * sc (eD EStar) N) = 8 * sc (eH + eD EStar) N
      rw [← mx_sc_add eH (eD EStar) N hNp]; ring
    rw [hK]
    show 8 * sc (eH + eD EStar) N ≤ min (sc (eh0 - 2 * cStar * eP) N)
      (0 + sc (eb + cStar * eP) N / min 1 (U ^ (3 / 2 : ℝ)))
    rw [zero_add]
    exact le_min (hP1 N hP1') (le_trans (hP2 N hP2') hdiv)

end Proofs

end ChaosF
