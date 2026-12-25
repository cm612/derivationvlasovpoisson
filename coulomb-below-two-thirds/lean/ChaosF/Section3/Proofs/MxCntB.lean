module

public import ChaosF.Section3.Proofs.MxCntA

/-! # Part F, Section 3: counting lemmas of `mixed_impulse`, third file (FILE MxCntB, prefix `mx_`)

Statement c2 (all speeds). The levels are dyadic in the speed `s = ‖p.2 - (D.bar u j).2‖`; on each
level the width is comparable to the width at the level, and `mx_c1K` (the constant `4000` in place
of `1000`) counts one level. -/

@[expose] public section

namespace ChaosF

namespace Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- The class data of the width are nonnegative. -/
lemma mx_w_data (N : ℕ) (κ : Cls) : 0 ≤ mx_hh N κ ∧ 0 ≤ mx_A0 N κ ∧ 0 ≤ mx_bcl N κ := by
  cases κ <;> refine ⟨?_, ?_, ?_⟩ <;> first | exact mx_sc_nonneg _ N | exact le_rfl

/-- The width decreases in the speed. -/
lemma mx_wd_anti (hh A0 bb V s : ℝ) (hb : 0 ≤ bb) (hV : 0 < V) (hVs : V ≤ s) :
    min hh (A0 + bb / min 1 (s ^ (3 / 2 : ℝ))) ≤ min hh (A0 + bb / min 1 (V ^ (3 / 2 : ℝ))) := by
  apply min_le_min_left
  refine add_le_add le_rfl ?_
  have hpos : 0 < min 1 (V ^ (3 / 2 : ℝ)) := lt_min one_pos (Real.rpow_pos_of_pos hV _)
  exact div_le_div_of_nonneg_left hb hpos (min_le_min_left _ (Real.rpow_le_rpow hV.le hVs (by norm_num)))

/-- The width at half the speed is at most four times the width. -/
lemma mx_wd_half (hh A0 bb V : ℝ) (hh0 : 0 ≤ hh) (hA : 0 ≤ A0) (hb : 0 ≤ bb) (hV : 0 < V) :
    min hh (A0 + bb / min 1 (V ^ (3 / 2 : ℝ))) ≤ 4 * min hh (A0 + bb / min 1 ((2 * V) ^ (3 / 2 : ℝ))) := by
  have hpow : (2 * V) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * V ^ (3 / 2 : ℝ) :=
    Real.mul_rpow (by norm_num) hV.le
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have ht0 : 0 ≤ V ^ (3 / 2 : ℝ) := Real.rpow_nonneg hV.le _
  have hc0 : 0 < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hat : min 1 ((2 : ℝ) ^ (3 / 2 : ℝ) * V ^ (3 / 2 : ℝ)) ≤ 4 * min 1 (V ^ (3 / 2 : ℝ)) := by
    have hcm := mul_le_mul_of_nonneg_right h2 ht0
    rcases le_total (V ^ (3 / 2 : ℝ)) 1 with h | h
    · rw [min_eq_right h]
      linarith [min_le_right 1 ((2 : ℝ) ^ (3 / 2 : ℝ) * V ^ (3 / 2 : ℝ))]
    · rw [min_eq_left h]
      linarith [min_le_left 1 ((2 : ℝ) ^ (3 / 2 : ℝ) * V ^ (3 / 2 : ℝ))]
  rw [hpow]
  have ha : 0 < min 1 ((2 : ℝ) ^ (3 / 2 : ℝ) * V ^ (3 / 2 : ℝ)) :=
    lt_min one_pos (mul_pos hc0 (Real.rpow_pos_of_pos hV _))
  have hbd : bb / min 1 (V ^ (3 / 2 : ℝ)) ≤ 4 * (bb / min 1 ((2 : ℝ) ^ (3 / 2 : ℝ) * V ^ (3 / 2 : ℝ))) := by
    have h1 : bb / min 1 (V ^ (3 / 2 : ℝ)) ≤
        bb / (min 1 ((2 : ℝ) ^ (3 / 2 : ℝ) * V ^ (3 / 2 : ℝ)) / 4) :=
      div_le_div_of_nonneg_left hb (div_pos ha (by norm_num)) (by linarith [hat])
    have h2' : bb / (min 1 ((2 : ℝ) ^ (3 / 2 : ℝ) * V ^ (3 / 2 : ℝ)) / 4) =
        4 * (bb / min 1 ((2 : ℝ) ^ (3 / 2 : ℝ) * V ^ (3 / 2 : ℝ))) := by
      rw [div_div_eq_mul_div]; ring
    linarith
  have hy : 0 ≤ bb / min 1 ((2 : ℝ) ^ (3 / 2 : ℝ) * V ^ (3 / 2 : ℝ)) := div_nonneg hb ha.le
  have hBA : A0 + bb / min 1 (V ^ (3 / 2 : ℝ)) ≤ 4 * (A0 + bb / min 1 ((2 : ℝ) ^ (3 / 2 : ℝ) * V ^ (3 / 2 : ℝ))) := by
    linarith
  rcases le_total hh (A0 + bb / min 1 ((2 : ℝ) ^ (3 / 2 : ℝ) * V ^ (3 / 2 : ℝ))) with h | h
  · rw [min_eq_left h]
    linarith [min_le_left hh (A0 + bb / min 1 (V ^ (3 / 2 : ℝ)))]
  · rw [min_eq_right h]
    linarith [min_le_right hh (A0 + bb / min 1 (V ^ (3 / 2 : ℝ)))]

/-- Dyadic levels: every speed `s ≤ 2^L E` lies in a level `l ≤ L` whose width dominates. -/
lemma mx_c2_lev (N : ℕ) (κ : Cls) (E s : ℝ) (L : ℕ) (hN : 0 < (N : ℝ)) (hE : 0 < E) 
    (hsL : s ≤ 2 ^ L * E) :
    ∃ l : ℕ, l ≤ L ∧ s ≤ 2 ^ l * E ∧ mx_width N κ (max E s) ≤ 4 * mx_width N κ (2 ^ l * E) := by
  obtain ⟨hh0, hA0, hb0⟩ := mx_w_data N κ
  have hex : ∃ l : ℕ, s ≤ 2 ^ l * E := ⟨L, hsL⟩
  obtain ⟨l, hlL, hl, hmin⟩ : ∃ l : ℕ, l ≤ L ∧ s ≤ 2 ^ l * E ∧ ∀ m < l, ¬ s ≤ 2 ^ m * E :=
    ⟨Nat.find hex, Nat.find_min' hex hsL, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  refine ⟨l, hlL, hl, ?_⟩
  rcases Nat.eq_zero_or_pos l with h0 | hpos
  · subst h0
    have hs' : s ≤ E := by simpa using hl
    rw [pow_zero, one_mul, max_eq_left hs']
    linarith [mx_width_nonneg hN κ E hE]
  · obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    have hgt : 2 ^ m * E < s := not_le.1 (hmin m (Nat.lt_succ_self m))
    have hVE : 0 < 2 ^ m * E := mul_pos (by positivity) hE
    have hEV : E ≤ 2 ^ m * E := le_mul_of_one_le_left hE.le (one_le_pow₀ (by norm_num))
    rw [max_eq_right (by linarith)]
    have e2 : (2 : ℝ) ^ (m + 1) * E = 2 * (2 ^ m * E) := by ring
    rw [e2]
    have k1 := mx_wd_anti (mx_hh N κ) (mx_A0 N κ) (mx_bcl N κ) (2 ^ m * E) s hb0 hVE hgt.le
    have k2 := mx_wd_half (mx_hh N κ) (mx_A0 N κ) (mx_bcl N κ) (2 ^ m * E) hh0 hA0 hb0 hVE
    unfold mx_width
    linarith

/-- The labels of one class, of one dyadic level, with the constant `4000` (copy of `mx_c1_sub`). -/
lemma mx_c1_subK {N : ℕ} (D : Block N) (κ : Cls) (u U : ℝ) (X : Fin N → Pos) (p z : Phase)
    (Q : Fin N → Prop) (W : ℝ)
    (hz : ref D.φ D.t₀ u z = p) (hQ : ∀ j, D.kind j = κ → j ∉ D.O → Q j) (hW : 8000 * mx_width N κ U ≤ W) :
    (Finset.univ.filter fun j : Fin N => D.kind j = κ ∧ j ∉ D.O ∧
      ‖X j - (D.bar u j).1‖ ≤ 4000 * mx_width N κ U ∧ ‖p.1 - X j‖ ≤ 4000 * mx_width N κ U ∧
      ‖p.2 - (D.bar u j).2‖ ≤ 8 * U) ⊆
    tubeCount D.φ D.t₀ (D.γ 0) (live D.O Q) (Icc u u) W U z := by
  intro j hj
  obtain ⟨-, hk, hO, h1, h2, h3⟩ := Finset.mem_filter.1 hj
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hO, hQ j hk hO⟩,
    ⟨u, Set.mem_Icc.2 ⟨le_rfl, le_rfl⟩, ?_, ?_⟩⟩
  · show ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ W
    rw [hz]
    have htri := norm_sub_le_norm_sub_add_norm_sub p.1 (X j) (D.bar u j).1
    linarith
  · show ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U
    rw [hz]
    linarith [norm_nonneg (p.2 - (D.bar u j).2)]

/-- c1 with the constant `4000`: one dyadic level of speeds (copy of `mx_c1`). -/
theorem mx_c1K (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → ∀ D : Block N, Block.Ready T pad Cf cf m₀ m₁ K CR f D →
      ∀ κ : Cls, ∀ l : ℕ, ∀ U : ℝ, U = 2 ^ l * sc eWr N → U ≤ (N : ℝ) ^ 5 →
      ∀ u ∈ Icc 0 D.tf, ∀ X : Fin N → Pos, ∀ p : Phase, ‖p‖ ≤ (N : ℝ) ^ 6 →
        ((Finset.univ.filter fun j : Fin N => D.kind j = κ ∧ j ∉ D.O ∧
          ‖X j - (D.bar u j).1‖ ≤ 4000 * mx_width N κ U ∧ ‖p.1 - X j‖ ≤ 4000 * mx_width N κ U ∧
          ‖p.2 - (D.bar u j).2‖ ≤ 8 * U).card : ℝ) ≤ CR * logScale N := by
  obtain ⟨N₀, hN₀⟩ := mx_c0 T pad Cf cf m₀ m₁ K CR
  refine ⟨max N₀ 2, fun f N hN D hR κ l U hU hU5 u hu X p hp => ?_⟩
  have hN' : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨z, hz, hzN⟩ := hN₀ f N hN' D hR u hu p hp
  have hkeq : ∀ j, D.kind j = cls D.φ D.t₀ (D.γ 0) m₀ D.O j := fun j => by
    unfold Block.kind; rw [hR.m₀_eq]
  have hUpos : 0 < U := by rw [hU]; exact mul_pos (by positivity) (mx_sc_pos _ N hNp)
  have hU5' : 2 ^ l * sc eWr N ≤ (N : ℝ) ^ 5 := by rw [← hU]; exact hU5
  have hu3 : u ≤ 3 * sc eH N := le_trans hu.2 (by linarith [hR.physical.range.2, mx_sc_nonneg eH N])
  have hum : u ∈ Icc 0 (3 * sc eH N) := ⟨hu.1, hu3⟩
  have hum2 : u ∈ Icc u (3 * sc eH N) := ⟨le_rfl, hu3⟩
  have hmxnn := mx_width_nonneg hNp κ U hUpos
  have hdur : ∀ e : ℝ, u - u ≤ sc e N / (2 ^ l * sc eWr N) := fun e => by
    rw [sub_self, ← hU]; exact div_nonneg (mx_sc_nonneg _ N) hUpos.le
  cases κ with
  | primary =>
    have hT := hR.ref.tracks_alpha (2 * cStar) (Or.inr rfl) eWr (by simp) l hU5' u hum u hum2
      (hdur _) z hzN
    rw [← hU] at hT
    have hα : eb + 2 * cStar / 2 * eP = eb + cStar * eP := by ring
    have hmx : mx_width N .primary U ≤ min (sc (eh0 - 2 * cStar * eP) N)
        (sc (eb + 2 * cStar / 2 * eP) N / min (U ^ (3 / 2 : ℝ)) 1) := by
      refine le_of_eq ?_
      show min (sc (eh0 - 2 * cStar * eP) N) (0 + sc (eb + cStar * eP) N / min 1 (U ^ (3 / 2 : ℝ))) =
        min (sc (eh0 - 2 * cStar * eP) N) (sc (eb + 2 * cStar / 2 * eP) N / min (U ^ (3 / 2 : ℝ)) 1)
      rw [hα, zero_add, min_comm (1 : ℝ) (U ^ (3 / 2 : ℝ))]
    have hsub := mx_c1_subK D .primary u U X p z (fun j => cls D.φ D.t₀ (D.γ 0) m₀ D.O j = .primary)
      (10000 * min (sc (eh0 - 2 * cStar * eP) N) (sc (eb + 2 * cStar / 2 * eP) N / min (U ^ (3 / 2 : ℝ)) 1))
      hz (fun j hk _ => (hkeq j).symm.trans hk) (by linarith [hmx])
    exact le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) hT
  | medium =>
    have hT := hR.ref.tracks_mid eWr (by simp) l hU5' u hum u hum2 (hdur _) z hzN
    rw [← hU] at hT
    have hmx : mx_width N .medium U ≤ midWidth N U := le_rfl
    have hsub := mx_c1_subK D .medium u U X p z (fun j => cls D.φ D.t₀ (D.γ 0) m₀ D.O j = .medium)
      (10000 * midWidth N U) hz (fun j hk _ => (hkeq j).symm.trans hk) (by linarith [hmx])
    exact le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) hT
  | secondary =>
    have hT := hR.ref.tracks .secondary eWr (by simp) l hU5' u hum u hum2 (hdur _) z hzN
    rw [← hU] at hT
    have hsc_le : sc (eh0 - aStar * eP) N ≤ sc eh0 N := by
      unfold sc; exact Real.rpow_le_rpow_of_exponent_le hNr (by norm_num [eP, eta, aStar])
    have hmx : mx_width N .secondary U ≤ tubeWidth N (sc ebs N) U := by
      show min (sc (eh0 - aStar * eP) N) (0 + sc ebs N / min 1 (U ^ (3 / 2 : ℝ))) ≤
        min (sc eh0 N) (sc ebs N / min (U ^ (3 / 2 : ℝ)) 1)
      rw [zero_add, min_comm (1 : ℝ) (U ^ (3 / 2 : ℝ))]
      exact le_min (le_trans (min_le_left _ _) hsc_le) (min_le_right _ _)
    have hsub := mx_c1_subK D .secondary u U X p z
      (fun j => cls D.φ D.t₀ (D.γ 0) m₀ D.O j = .secondary ∧
        ¬ AddMedium D.φ D.t₀ (D.γ 0) m₀ D.O j)
      (10000 * tubeWidth N (sc ebs N) U) hz
      (fun j hk hO => ⟨(hkeq j).symm.trans hk, fun hA => hA.1 (mx_cls_sec _ _ _ _ _ j ((hkeq j).symm.trans hk))⟩)
      (by linarith [hmx])
    exact le_trans (Nat.cast_le.2 (Finset.card_le_card hsub)) hT


/-- c2: all speeds, at most `C logScale N ^ 2` labels. -/
theorem mx_c2 (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → ∀ D : Block N, Block.Ready T pad Cf cf m₀ m₁ K CR f D →
      ∀ κ : Cls, ∀ u ∈ Icc 0 D.tf, ∀ X : Fin N → Pos, ∀ p : Phase, ‖p‖ ≤ (N : ℝ) ^ 6 →
        ((Finset.univ.filter fun j : Fin N => D.kind j = κ ∧ j ∉ D.O ∧
          ‖p.2 - (D.bar u j).2‖ ≤ (N : ℝ) ^ 4 ∧
          ‖X j - (D.bar u j).1‖ ≤ 1000 * mx_width N κ (max (sc eWr N) ‖p.2 - (D.bar u j).2‖) ∧
          ‖p.1 - X j‖ ≤ 1000 * mx_width N κ (max (sc eWr N) ‖p.2 - (D.bar u j).2‖)).card : ℝ)
          ≤ C * logScale N ^ 2 := by
  obtain ⟨N₁, hN₁⟩ := mx_c1K T pad Cf cf m₀ m₁ K CR
  refine ⟨(5 / Real.log 2 + 2) * max CR 0, max N₁ 2, fun f N hN D hR κ u hu X p hp => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNr1 : (1 : ℝ) ≤ N := by linarith
  have heW : eWr = -(86549 / 1000000) := by unfold eWr eta; norm_num
  have hE0 : 0 < sc eWr N := mx_sc_pos _ N hNp
  have hE1 : sc eWr N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNr1 (by rw [heW]; norm_num)
  have hkey : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 5 * sc eWr N := by
    have h5 : sc (5 + eWr) N = (N : ℝ) ^ 5 * sc eWr N := by
      unfold sc
      rw [Real.rpow_add hNp, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h4 : (N : ℝ) ^ 4 ≤ sc (5 + eWr) N := by
      unfold sc
      rw [show (N : ℝ) ^ 4 = (N : ℝ) ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast]]
      exact Real.rpow_le_rpow_of_exponent_le hNr1 (by rw [heW]; norm_num)
    rw [h5] at h4
    exact h4
  set E := sc eWr N with hEdef
  have hx1 : (1 : ℝ) ≤ (N : ℝ) ^ 4 / E :=
    (one_le_div hE0).2 (le_trans hE1 (one_le_pow₀ hNr1))
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx1 (by norm_num : (1 : ℝ) < 2)
  have hA : (N : ℝ) ^ 4 ≤ (2 : ℝ) ^ (n + 1) * E := ((div_lt_iff₀ hE0).1 hn2).le
  have hx5 : (N : ℝ) ^ 4 / E ≤ (N : ℝ) ^ 5 := (div_le_iff₀ hE0).2 hkey
  have hpn : (2 : ℝ) ^ n ≤ (N : ℝ) ^ 5 := le_trans hn1 hx5
  have hLN : (2 : ℝ) ^ (n + 1) * E ≤ (N : ℝ) ^ 5 := by
    have hB : (2 : ℝ) ^ n * E ≤ (N : ℝ) ^ 4 := (le_div_iff₀ hE0).1 hn1
    calc (2 : ℝ) ^ (n + 1) * E = 2 * ((2 : ℝ) ^ n * E) := by ring
      _ ≤ 2 * (N : ℝ) ^ 4 := by linarith
      _ ≤ (N : ℝ) ^ 4 * N := by nlinarith [pow_pos hNp 4]
      _ = (N : ℝ) ^ 5 := by ring
  have hLS : logScale N = Real.log (2 * N) := rfl
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN1 : 1 ≤ logScale N := by
    rw [hLS]
    have h4 : Real.exp 1 ≤ 2 * N := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at this
  have hnlog : (n : ℝ) ≤ 5 * logScale N / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have h1 : Real.log ((2 : ℝ) ^ n) ≤ Real.log ((N : ℝ) ^ 5) :=
      Real.log_le_log (by positivity) hpn
    rw [Real.log_pow, Real.log_pow] at h1
    have h2 : Real.log N ≤ logScale N := by
      rw [hLS]; exact Real.log_le_log hNp (by linarith)
    push_cast at h1
    linarith
  have hL : ((n + 1 + 1 : ℕ) : ℝ) ≤ (5 / Real.log 2 + 2) * logScale N := by
    push_cast
    have e : 5 * logScale N / Real.log 2 = 5 / Real.log 2 * logScale N := by ring
    rw [add_mul]
    linarith [hnlog, hlogN1]
  have hsub : (Finset.univ.filter fun j : Fin N => D.kind j = κ ∧ j ∉ D.O ∧
      ‖p.2 - (D.bar u j).2‖ ≤ (N : ℝ) ^ 4 ∧
      ‖X j - (D.bar u j).1‖ ≤ 1000 * mx_width N κ (max E ‖p.2 - (D.bar u j).2‖) ∧
      ‖p.1 - X j‖ ≤ 1000 * mx_width N κ (max E ‖p.2 - (D.bar u j).2‖)) ⊆
      (Finset.range (n + 1 + 1)).biUnion (fun l => Finset.univ.filter fun j : Fin N => D.kind j = κ ∧ j ∉ D.O ∧
        ‖X j - (D.bar u j).1‖ ≤ 4000 * mx_width N κ (2 ^ l * E) ∧
        ‖p.1 - X j‖ ≤ 4000 * mx_width N κ (2 ^ l * E) ∧
        ‖p.2 - (D.bar u j).2‖ ≤ 8 * (2 ^ l * E)) := by
    intro j hj
    obtain ⟨-, hk, hO, hs, h1, h2⟩ := Finset.mem_filter.1 hj
    obtain ⟨l, hlL, hl, hw⟩ := mx_c2_lev N κ E ‖p.2 - (D.bar u j).2‖ (n + 1) hNp hE0
      (le_trans hs hA)
    have hpos : 0 < 2 ^ l * E := mul_pos (pow_pos two_pos l) hE0
    have hwn := mx_width_nonneg hNp κ (2 ^ l * E) hpos
    refine Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 (by omega), Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, hO, ?_, ?_, ?_⟩⟩
    · linarith
    · linarith
    · linarith
  have hcard : (Finset.univ.filter fun j : Fin N => D.kind j = κ ∧ j ∉ D.O ∧
      ‖p.2 - (D.bar u j).2‖ ≤ (N : ℝ) ^ 4 ∧
      ‖X j - (D.bar u j).1‖ ≤ 1000 * mx_width N κ (max E ‖p.2 - (D.bar u j).2‖) ∧
      ‖p.1 - X j‖ ≤ 1000 * mx_width N κ (max E ‖p.2 - (D.bar u j).2‖)).card ≤
      ∑ l ∈ Finset.range (n + 1 + 1), (Finset.univ.filter fun j : Fin N => D.kind j = κ ∧ j ∉ D.O ∧
        ‖X j - (D.bar u j).1‖ ≤ 4000 * mx_width N κ (2 ^ l * E) ∧
        ‖p.1 - X j‖ ≤ 4000 * mx_width N κ (2 ^ l * E) ∧
        ‖p.2 - (D.bar u j).2‖ ≤ 8 * (2 ^ l * E)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcardR : ((Finset.univ.filter fun j : Fin N => D.kind j = κ ∧ j ∉ D.O ∧
      ‖p.2 - (D.bar u j).2‖ ≤ (N : ℝ) ^ 4 ∧
      ‖X j - (D.bar u j).1‖ ≤ 1000 * mx_width N κ (max E ‖p.2 - (D.bar u j).2‖) ∧
      ‖p.1 - X j‖ ≤ 1000 * mx_width N κ (max E ‖p.2 - (D.bar u j).2‖)).card : ℝ) ≤
      ∑ l ∈ Finset.range (n + 1 + 1), ((Finset.univ.filter fun j : Fin N => D.kind j = κ ∧ j ∉ D.O ∧
        ‖X j - (D.bar u j).1‖ ≤ 4000 * mx_width N κ (2 ^ l * E) ∧
        ‖p.1 - X j‖ ≤ 4000 * mx_width N κ (2 ^ l * E) ∧
        ‖p.2 - (D.bar u j).2‖ ≤ 8 * (2 ^ l * E)).card : ℝ) := by
    exact_mod_cast hcard
  have hlev : ∀ l ∈ Finset.range (n + 1 + 1), ((Finset.univ.filter fun j : Fin N => D.kind j = κ ∧ j ∉ D.O ∧
        ‖X j - (D.bar u j).1‖ ≤ 4000 * mx_width N κ (2 ^ l * E) ∧
        ‖p.1 - X j‖ ≤ 4000 * mx_width N κ (2 ^ l * E) ∧
        ‖p.2 - (D.bar u j).2‖ ≤ 8 * (2 ^ l * E)).card : ℝ) ≤ CR * logScale N := by
    intro l hl
    have hl' : l ≤ n + 1 := by have := Finset.mem_range.1 hl; omega
    have hU5 : 2 ^ l * E ≤ (N : ℝ) ^ 5 :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hl') hE0.le) hLN
    exact hN₁ f N hN1 D hR κ l (2 ^ l * E) rfl hU5 u hu X p hp
  have hsum := Finset.sum_le_sum hlev
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hM : 0 ≤ max CR 0 := le_max_right _ _
  have hLS0 : 0 ≤ logScale N := by linarith
  calc ((Finset.univ.filter fun j : Fin N => D.kind j = κ ∧ j ∉ D.O ∧
      ‖p.2 - (D.bar u j).2‖ ≤ (N : ℝ) ^ 4 ∧
      ‖X j - (D.bar u j).1‖ ≤ 1000 * mx_width N κ (max E ‖p.2 - (D.bar u j).2‖) ∧
      ‖p.1 - X j‖ ≤ 1000 * mx_width N κ (max E ‖p.2 - (D.bar u j).2‖)).card : ℝ)
      ≤ ((n + 1 + 1 : ℕ) : ℝ) * (CR * logScale N) := le_trans hcardR (by
        simpa using hsum)
    _ ≤ ((n + 1 + 1 : ℕ) : ℝ) * (max CR 0 * logScale N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hLS0) (Nat.cast_nonneg _)
    _ ≤ ((5 / Real.log 2 + 2) * logScale N) * (max CR 0 * logScale N) :=
        mul_le_mul_of_nonneg_right hL (mul_nonneg hM hLS0)
    _ = (5 / Real.log 2 + 2) * max CR 0 * logScale N ^ 2 := by ring

end Proofs

end ChaosF
