module

public import ChaosF.Section3.Proofs.RegRestart
public import ChaosF.Section3.Proofs.RegBasicRef
public import ChaosF.Section3.Proofs.RegOccupation2

/-! # Part F, Section 3: the regular partners of a label, piece by piece (FILE 5, prefix `rp_`, part 4)

For a label `i` and a block of times `[s, s']`, the regular partners `j` of `i` whose relative velocity at time `0` is of
size `U` are counted by the tube tests of `RefTests`: at a time of the window, `j` is within the tube of width
`max(b_j, b/U)`-type around the reference path of the mark of `i`, at relative speed at most `16 U`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- The scale absorptions used for the partners: `12 H δ₀ ≤ b_j` on primary and medium labels, `2 H d_s ≤ b_s` on secondary ones. -/
lemma rp_absorb : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 1 ≤ n ∧ 12 * sc eH n * sc ed0 n ≤ sc eb n ∧
    12 * sc eH n * sc (eD lStar) n ≤ sc (eB lStar) n ∧ 2 * sc eH n * sc eds n ≤ sc ebs n := by
  obtain ⟨A, hA⟩ := rg_pow_small (eH + ed0) eb 12 1 (by unfold eH ed0 eb eta; norm_num) (by norm_num) (by norm_num)
  obtain ⟨B, hB⟩ := rg_pow_small (eH + eD lStar) (eB lStar) 12 1 (by unfold eH eD eB lStar eP ed0 eb eta; norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨C, hC⟩ := rg_pow_small (eH + eds) ebs 2 1 (by unfold eH eds ebs eta; norm_num) (by norm_num) (by norm_num)
  refine ⟨max (max A B) (max C 1), fun n hn => ?_⟩
  have hA0 : A ≤ n := le_trans (le_trans (le_max_left A B) (le_max_left (max A B) (max C 1))) hn
  have hB0 : B ≤ n := le_trans (le_trans (le_max_right A B) (le_max_left (max A B) (max C 1))) hn
  have hC0 : C ≤ n := le_trans (le_trans (le_max_left C 1) (le_max_right (max A B) (max C 1))) hn
  have h1 : 1 ≤ n := le_trans (le_trans (le_max_right C 1) (le_max_right (max A B) (max C 1))) hn
  have hA' := hA n hA0
  have hB' := hB n hB0
  have hC' := hC n hC0
  have m1 := rs_sc_mul eH ed0 n h1
  have m2 := rs_sc_mul eH (eD lStar) n h1
  have m3 := rs_sc_mul eH eds n h1
  have e1 : 12 * sc eH n * sc ed0 n ≤ sc eb n := by rw [mul_assoc, rs_sc_mul _ _ _ h1]; linarith
  have e2 : 12 * sc eH n * sc (eD lStar) n ≤ sc (eB lStar) n := by rw [mul_assoc, rs_sc_mul _ _ _ h1]; linarith
  have e3 : 2 * sc eH n * sc eds n ≤ sc ebs n := by rw [mul_assoc, rs_sc_mul _ _ _ h1]; linarith
  exact ⟨h1, e1, e2, e3⟩

/-- The displaced nonsecondary bounds: `δ₀ ≤ d_s`. -/
lemma rp_delta_le (D : Block N) (hN : 1 ≤ N) (j : Fin N) : D.δ₀ j ≤ sc eds N := by
  unfold Block.δ₀
  split_ifs
  · exact rg_sc_le (by unfold ed0 eds eta; norm_num) N hN
  · exact rg_sc_le (by unfold eD lStar eP ed0 eds eta; norm_num) N hN

/-- The tails of a regular partner: position within `b_j` and velocity within `6 d_s`, before its entry. -/
lemma rp_tail (D : Block N) (hD : D.Physical T pad f) (hpad : D.tf < pad) (hN : 2 ≤ N) (H : Entries N)
    (hH : H.IsHistory D) {t : ℝ} (hyp : rb_Hyp D H t) (ht : t ≤ D.tf) {u : ℝ} (hu : u ∈ Icc 0 t) {i j : Fin N}
    (hj : j ∈ H.partners D u i)
    (hab : 1 ≤ N ∧ 12 * sc eH N * sc ed0 N ≤ sc eb N ∧ 12 * sc eH N * sc (eD lStar) N ≤ sc (eB lStar) N ∧
      2 * sc eH N * sc eds N ≤ sc ebs N) :
    ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ sc (ebHat (D.kind j)) N ∧ ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ 6 * sc eds N := by
  obtain ⟨hN1, hp, hm, hs⟩ := hab
  have huD : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.trans ht⟩
  have hse : u ≤ H.entry D j := (rh_source D hD hpad hN H hH hyp ht hu hj).1
  have hdel := rp_delta_le D hN1 j
  have hsd : 0 ≤ sc eds N := (rs_sc_pos _ N hN1).le
  rcases (show D.kind j = Cls.primary ∨ D.kind j = Cls.medium ∨ D.kind j = Cls.secondary by
    cases D.kind j <;> simp) with hk | hk | hk
  · have hs' := rh_source D hD hpad hN H hH hyp ht hu hj
    obtain ⟨h1, h2⟩ := hs'.2 (by rw [hk]; decide)
    have hδ : D.δ₀ j = sc ed0 N := by unfold Block.δ₀; simp [hk]
    have hb : ebHat (D.kind j) = eb := by rw [hk]; rfl
    rw [hδ] at h1 h2
    rw [hb]
    refine ⟨?_, ?_⟩
    · calc ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 12 * sc eH N * sc ed0 N := h2
        _ ≤ sc eb N := hp
    · calc ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ 6 * sc ed0 N := h1
        _ ≤ 6 * sc eds N := by nlinarith [rg_sc_le (by unfold ed0 eds eta; norm_num : ed0 ≤ eds) N hN1]
  · have hs' := rh_source D hD hpad hN H hH hyp ht hu hj
    obtain ⟨h1, h2⟩ := hs'.2 (by rw [hk]; decide)
    have hδ : D.δ₀ j = sc (eD lStar) N := by unfold Block.δ₀; simp [hk]
    have hb : ebHat (D.kind j) = eB lStar := by rw [hk]; rfl
    rw [hδ] at h1 h2
    rw [hb]
    refine ⟨?_, ?_⟩
    · calc ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 12 * sc eH N * sc (eD lStar) N := h2
        _ ≤ sc (eB lStar) N := hm
    · calc ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ 6 * sc (eD lStar) N := h1
        _ ≤ 6 * sc eds N := by nlinarith [rp_delta_le D hN1 j, hδ]
  · have hs' := rh_sec D hD hpad hN1 H hH huD hse hk
    have hb : ebHat (D.kind j) = ebs := by rw [hk]; rfl
    rw [hb]
    refine ⟨?_, ?_⟩
    · calc ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 2 * sc eH N * sc eds N := hs'.2
        _ ≤ sc ebs N := hs
    · nlinarith [hs'.1]

/-- The relative velocity of two labels changes by at most `sc eUm / 100` before time `u`, for every pair. -/
lemma rp_pair {Cf cf : ℝ} (hC : ChaosData T pad Cf cf f) {n : ℕ} (hn : 1 ≤ n)
    (hsm : 8 * sc eds n + 4 * max Cf 0 * sc eH n ≤ 1 / 100 * sc eUm n) (D : Block n) (H : Entries n)
    (hH : H.IsHistory D) (hD : D.Physical T pad f) (hpad : D.tf < pad) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    (i j : Fin n) (hi : u ≤ H.entry D i) (hj : u ≤ H.entry D j) :
    ‖((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)‖ ≤ 1 / 100 * sc eUm n := by
  have hvi := rg_vel_change D H hH hD hpad hC hu hi
  have hvj := rg_vel_change D H hH hD hpad hC hu hj
  have hsplit : ((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2) =
      ((D.γ u i).2 - (D.γ 0 i).2) - ((D.γ u j).2 - (D.γ 0 j).2) := by abel
  rw [hsplit]
  have hnorm := norm_sub_le ((D.γ u i).2 - (D.γ 0 i).2) ((D.γ u j).2 - (D.γ 0 j).2)
  have g1 := rg_guard_le_eds n hn (D.kind i)
  have g2 := rg_guard_le_eds n hn (D.kind j)
  have hCu := mul_le_mul_of_nonneg_left (hu.2.trans hD.range.2) hC.C_pos.le
  have hmx : Cf * (2 * sc eH n) ≤ max Cf 0 * (2 * sc eH n) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by have := rs_sc_pos eH n hn; linarith)
  linarith

/-- The partner `j` of `i` at time `u`, against the reference path of the mark `z` of `i`: positions within
`3 ê (u - s) + b + b_j`, and relative speed at most `16 U`. -/
lemma rp_meet {Cf cf : ℝ} (hC : ChaosData T pad Cf cf f) {n : ℕ} (hN : 2 ≤ n)
    (hsm : 8 * sc eds n + 4 * max Cf 0 * sc eH n ≤ 1 / 100 * sc eUm n)
    (hab : 1 ≤ n ∧ 12 * sc eH n * sc ed0 n ≤ sc eb n ∧ 12 * sc eH n * sc (eD lStar) n ≤ sc (eB lStar) n ∧
      2 * sc eH n * sc eds n ≤ sc ebs n)
    (D : Block n) (hD : D.Physical T pad f) (hpad : D.tf < pad) (H : Entries n) (hH : H.IsHistory D)
    {t : ℝ} (hyp : rb_Hyp D H t) (ht : t ≤ D.tf) {i : Fin n} (hti : t ≤ H.entry D i) {s : ℝ} (hs : s ∈ Icc 0 t)
    (z : Phase) (hz : ∀ u ∈ Icc s t, ‖(D.γ u i).2 - (ref D.φ D.t₀ u z).2‖ ≤ 3 * H.eHat D t i ∧
        ‖(D.γ u i).1 - (ref D.φ D.t₀ u z).1‖ ≤ 3 * H.eHat D t i * (u - s))
    {U : ℝ} (hU : sc eUm n ≤ U) (hsU : sc eds n ≤ U) (hê : H.eHat D t i ≤ U)
    {u : ℝ} (hu : u ∈ Icc s t) {j : Fin n} (hj : j ∈ H.partners D u i)
    (hrel : ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U) :
    ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 3 * H.eHat D t i * (u - s) + sc eb n + sc (ebHat (D.kind j)) n ∧
      ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U := by
  have hn1 : 1 ≤ n := hab.1
  have huT : u ∈ Icc 0 t := ⟨hs.1.trans hu.1, hu.2⟩
  have huD : u ∈ Icc 0 D.tf := ⟨huT.1, huT.2.trans ht⟩
  have hse : u ≤ H.entry D j := (rh_source D hD hpad hN H hH hyp ht huT hj).1
  have htail := rp_tail D hD hpad hN H hH hyp ht huT hj hab
  have hpr := rp_pair hC hn1 hsm D H hH hD hpad huD i j (huT.2.trans hti) hse
  have hzu := hz u hu
  have hr : ‖(D.γ u i).1 - (D.γ u j).1‖ ≤ sc eb n := (Finset.mem_filter.1 hj).2.2.2.2
  have hpos : ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 3 * H.eHat D t i * (u - s) + sc eb n + sc (ebHat (D.kind j)) n := by
    have e : (ref D.φ D.t₀ u z).1 - (D.bar u j).1 = ((ref D.φ D.t₀ u z).1 - (D.γ u i).1) +
        ((D.γ u i).1 - (D.γ u j).1) + ((D.γ u j).1 - (D.bar u j).1) := by abel
    rw [e]
    have a1 := norm_add_le (((ref D.φ D.t₀ u z).1 - (D.γ u i).1) + ((D.γ u i).1 - (D.γ u j).1))
      ((D.γ u j).1 - (D.bar u j).1)
    have a2 := norm_add_le ((ref D.φ D.t₀ u z).1 - (D.γ u i).1) ((D.γ u i).1 - (D.γ u j).1)
    rw [norm_sub_rev (ref D.φ D.t₀ u z).1] at a2
    have h1 := hzu.2
    rw [norm_sub_rev] at h1
    linarith [htail.1]
  refine ⟨hpos, ?_⟩
  have hvel : ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U := by
    have e : (ref D.φ D.t₀ u z).2 - (D.bar u j).2 = ((ref D.φ D.t₀ u z).2 - (D.γ u i).2) +
        ((((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)) + ((D.γ 0 i).2 - (D.γ 0 j).2)) +
        ((D.γ u j).2 - (D.bar u j).2) := by abel
    rw [e]
    have a1 := norm_add_le (((ref D.φ D.t₀ u z).2 - (D.γ u i).2) +
        ((((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)) + ((D.γ 0 i).2 - (D.γ 0 j).2)))
      ((D.γ u j).2 - (D.bar u j).2)
    have a2 := norm_add_le ((ref D.φ D.t₀ u z).2 - (D.γ u i).2)
      ((((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)) + ((D.γ 0 i).2 - (D.γ 0 j).2))
    have a3 := norm_add_le (((D.γ u i).2 - (D.γ u j).2) - ((D.γ 0 i).2 - (D.γ 0 j).2)) ((D.γ 0 i).2 - (D.γ 0 j).2)
    have h1 := hzu.1
    rw [norm_sub_rev] at h1
    have hU0 : 0 ≤ U := (rs_sc_pos _ n hn1).le.trans hU
    linarith [htail.2]
  exact hvel

lemma rp_m_le {U : ℝ} (hU : 0 < U) : min (U ^ (3 / 2 : ℝ)) 1 ≤ U := by
  rcases le_total U 1 with h | h
  · have h' : U ^ (3 / 2 : ℝ) ≤ U := by
      calc U ^ (3 / 2 : ℝ) ≤ U ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hU h (by norm_num)
        _ = U := Real.rpow_one U
    exact (min_le_left _ _).trans h'
  · exact (min_le_right _ _).trans h

lemma rp_add_kind (D : Block N) (j : Fin N) (h : AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j) : D.kind j = Cls.medium := by
  unfold Block.kind S3.cls
  rw [if_neg h.1, if_pos (Or.inr h)]

lemma rp_ebHat_bounds (N : ℕ) (hN : 1 ≤ N) (κ : Cls) : sc eb N ≤ sc (ebHat κ) N ∧ sc (ebHat κ) N ≤ sc eh0 N := by
  cases κ
  · exact ⟨le_rfl, rg_sc_le (by unfold ebHat eb eh0 eta; norm_num) N hN⟩
  · exact ⟨rg_sc_le (by unfold ebHat eB eb lStar eP eta; norm_num) N hN, rg_sc_le (by unfold ebHat eB eb lStar eP eh0 eta; norm_num) N hN⟩
  · exact ⟨rg_sc_le (by unfold ebHat eb ebs eta; norm_num) N hN, rg_sc_le (by unfold ebHat ebs eh0 eta; norm_num) N hN⟩

lemma rp_min5 {P h0 q : ℝ} (h0p : 0 ≤ h0) (hq : 0 ≤ q) (h1 : P ≤ 5 * h0) (h2 : P ≤ 5 * q) :
    P ≤ 10000 * min h0 q := by
  rcases min_choice h0 q with h | h <;> rw [h] <;> linarith

lemma rp_card5 {N : ℕ} (A B C D E : Finset (Fin N)) :
    (A ∪ B ∪ C ∪ D ∪ E).card ≤ A.card + B.card + C.card + D.card + E.card := by
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le (A ∪ B ∪ C ∪ D) E
  have := Finset.card_union_le (A ∪ B ∪ C) D
  have := Finset.card_union_le (A ∪ B) C
  have := Finset.card_union_le A B
  omega

lemma rp_union_real {N : ℕ} (J A B C D E : Finset (Fin N)) (h : J ⊆ A ∪ B ∪ C ∪ D ∪ E) :
    (J.card : ℝ) ≤ A.card + B.card + C.card + D.card + E.card := by
  exact_mod_cast (Finset.card_le_card h).trans (rp_card5 A B C D E)

lemma rp_qfacts {U b : ℝ} (hU : 0 < U) (hb : 0 ≤ b) :
    0 ≤ b / min (U ^ (3 / 2 : ℝ)) 1 ∧ b ≤ b / min (U ^ (3 / 2 : ℝ)) 1 ∧
      b / U ≤ b / min (U ^ (3 / 2 : ℝ)) 1 := by
  have hm : 0 < min (U ^ (3 / 2 : ℝ)) 1 := lt_min (Real.rpow_pos_of_pos hU _) one_pos
  have hm1 : min (U ^ (3 / 2 : ℝ)) 1 ≤ 1 := min_le_right _ _
  refine ⟨div_nonneg hb hm.le, ?_, div_le_div_of_nonneg_left hb hm (rp_m_le hU)⟩
  rw [le_div_iff₀ hm]
  nlinarith [mul_nonneg (sub_nonneg.2 hm1) hb]

lemma rp_mem_live {N : ℕ} (O : Finset (Fin N)) (Q : Fin N → Prop) (j : Fin N) (h1 : j ∉ O) (h2 : Q j) :
    j ∈ live O Q := by
  unfold live
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩

/-- **Counting the partners** (`rc_piece`): for a window `[s, s']` of length `≈ 1/U`, the regular partners of `i` with
relative velocity in `[U, 2U]` at time `0` are at most `5 C_R logScale N`. -/
theorem rc_piece (T pad Cf cf : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ m₀ : ℕ, ∀ CR : ℝ, 0 < CR → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f →
      D.tf < pad → D.m₀ = m₀ → RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O →
      ∀ H : Entries N, H.IsHistory D → ∀ t : ℝ, rb_Hyp D H t → t ≤ D.tf → ∀ i : Fin N, i ∉ D.O →
      t ≤ H.entry D i → ∀ l : ℕ, ∀ U : ℝ, U = 2 ^ l * sc eUm N → U ≤ (N : ℝ) ^ 5 →
      ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ t → (s' - s) * U ≤ H.hi D t i →
      ((Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc s s', j ∈ H.partners D u i) ∧
          U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U)).card : ℝ) ≤ C * logScale N := by
  refine ⟨10, by norm_num, fun m₀ CR hCR => ⟨5 * CR, by linarith, ?_⟩⟩
  classical
  obtain ⟨N_R, hR⟩ := rr_restart T pad Cf cf
  obtain ⟨N_A, hA⟩ := rp_absorb
  obtain ⟨N_P, hP⟩ := rg_pair_gen_small (le_max_right Cf 0)
  obtain ⟨N_E, hEE⟩ := rr_eHat_le (T := T) (pad := pad)
  refine ⟨max (max N_R N_A) (max (max N_P N_E) 2), fun f hf N hN D hD hpad hm RT H hH t hyp ht i hiO hti l U hUd hU5
    s s' hs0 hss' hs't hdur => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNR, hNA⟩, ⟨hNP, hNE⟩, hN2⟩ := hN
  subst hm
  subst hUd
  set U := 2 ^ l * sc eUm N with hU_def
  have hN1 : 1 ≤ N := by omega
  have hsm := hP N hNP
  have hab := hA N hNA
  have ht0 : 0 ≤ t := (hs0.trans hss').trans hs't
  have hsH : 0 ≤ sc eH N := (rs_sc_pos _ N hN1).le
  have hsH3 : s' ≤ 3 * sc eH N := by linarith [hD.range.2]
  have hE_e : H.eHat D t i ≤ sc eds N := hEE f N hNE D H hD hpad hH ⟨ht0, ht⟩ i hti
  have hê0 : 0 < H.eHat D t i := rh_eHat_pos D hD H hH hN1 ht0 i
  have hUpos : 0 < U := mul_pos (by positivity) (rs_sc_pos _ N hN1)
  have hUe : sc eUm N ≤ U := le_mul_of_one_le_left (rs_sc_pos _ N hN1).le (one_le_pow₀ (by norm_num))
  have hsU : sc eds N ≤ U := le_trans (rg_sc_le (by unfold eds eUm eU lStar eP eta; norm_num) N hN1) hUe
  have hêU : H.eHat D t i ≤ U := hE_e.trans hsU
  have hcase : (s' - s) * U ≤ sc ehs N ∨ (s' - s) * U ≤ min (sc eh0 N) (sc eb N / H.eHat D t i) :=
    le_max_iff.1 hdur
  have hX0 : (s' - s) * U ≤ sc eh0 N := by
    rcases hcase with h | h
    · exact h.trans (rg_sc_le (by unfold ehs eh0 eta; norm_num) N hN1)
    · exact h.trans (min_le_left _ _)
  have hdur_s : s' - s ≤ sc eh0 N / U := (le_div_iff₀ hUpos).2 hX0
  obtain ⟨z, -, hzN, hzb⟩ := hR f hf N hNR D hD hpad H hH t hyp ht i hiO (RT.speed i hiO).2 hti s ⟨hs0, hss'.trans hs't⟩
  have hsI : Icc s t ⊆ Icc 0 t := fun x hx => ⟨hs0.trans hx.1, hx.2⟩
  have hU5' : (2 : ℝ) ^ l * sc eUm N ≤ (N : ℝ) ^ 5 := hU5
  have hs3 : s ∈ Icc 0 (3 * sc eH N) := ⟨hs0, hss'.trans hsH3⟩
  have hs3' : s' ∈ Icc s (3 * sc eH N) := ⟨hss', hsH3⟩
  -- the five tubes
  obtain ⟨Tk, hTk⟩ : ∃ Tk : Cls → Finset (Fin N), ∀ κ, Tk κ = tubeCount D.φ D.t₀ (D.γ 0)
      (live D.O fun j => cls D.φ D.t₀ (D.γ 0) D.m₀ D.O j = κ ∧ ¬ AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j)
      (Icc s s') (10000 * tubeWidth N (sc (ebHat κ) N) U) U z := ⟨_, fun κ => rfl⟩
  obtain ⟨Tadd, hTadd⟩ : ∃ Ta : Finset (Fin N), Ta = tubeCount D.φ D.t₀ (D.γ 0)
      (live D.O fun j => AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j) (Icc s s') (10 * max (sc (eB lStar) N) (sc eb N / U)) U z :=
    ⟨_, rfl⟩
  obtain ⟨Tsh, hTsh⟩ : ∃ Ts : Finset (Fin N), Ts = tubeCount D.φ D.t₀ (D.γ 0) (live D.O fun _ => True) (Icc s s')
      (10000 * (sc (ehs + eds) N / min 1 U)) U z := ⟨_, rfl⟩
  have hTk_card : ∀ κ, (Tk κ).card ≤ CR * logScale N := fun κ => by
    rw [hTk]
    exact RT.tracks κ eUm (by simp) l hU5' s hs3 s' hs3' hdur_s z hzN
  have hTadd_card : (Tadd).card ≤ CR * logScale N := by
    rw [hTadd]
    exact RT.tracks_add eUm (by simp) l hUe hU5' s hs3 s' hs3' hdur_s z hzN
  have hsh_card : (s' - s) * U ≤ sc ehs N → (Tsh).card ≤ CR * logScale N := fun h => by
    rw [hTsh]
    exact RT.tracks_short l hU5' s hs3 s' hs3' ((le_div_iff₀ hUpos).2 h) z hzN
  have hL0 : 0 ≤ logScale N := by linarith [ro_logScale_ge hN2]
  have hsc0 : ∀ a, 0 ≤ sc a N := fun a => (rs_sc_pos a N hN1).le
  have hbb : ∀ κ : Cls, 0 ≤ sc (ebHat κ) N := fun κ => hsc0 _
  -- the common partner data: for `j` in the filter, a time `u` and the two estimates
  have hpart : ∀ j : Fin N, (∃ u ∈ Icc s s', j ∈ H.partners D u i) → U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ →
      ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U → ∃ u ∈ Icc s s', j ∈ H.partners D u i ∧
        ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 3 * (H.eHat D t i * (s' - s)) + sc eb N + sc (ebHat (D.kind j)) N ∧
        ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U := by
    rintro j ⟨u, hu, hj⟩ - hhi
    have huI : u ∈ Icc s t := ⟨hu.1, hu.2.trans hs't⟩
    obtain ⟨hp, hv⟩ := rp_meet hf hN2 hsm hab D hD hpad H hH hyp ht hti ⟨hs0, hss'.trans hs't⟩ z hzb hUe hsU hêU huI hj hhi
    refine ⟨u, hu, hj, ?_, hv⟩
    have hm3 : 3 * H.eHat D t i * (u - s) ≤ 3 * (H.eHat D t i * (s' - s)) := by
      have h := mul_le_mul_of_nonneg_left (show u - s ≤ s' - s by linarith [hu.2]) hê0.le
      nlinarith
    linarith
  have hEq0 : ((∅ : Finset (Fin N)).card : ℝ) = 0 := by simp
  have memK : ∀ (κ : Cls) (j : Fin N) (u : ℝ), u ∈ Icc s s' → j ∉ D.O → D.kind j = κ →
      ¬ AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j →
      ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10000 * tubeWidth N (sc (ebHat κ) N) U →
      ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U → j ∈ Tk κ := by
    intro κ j u hu hjO hκ hna hw hv
    rw [hTk]; unfold tubeCount; rw [Finset.mem_filter]
    refine ⟨?_, u, hu, hw, hv⟩
    exact rp_mem_live _ _ j hjO ⟨hκ, hna⟩
  have memAdd : ∀ (j : Fin N) (u : ℝ), u ∈ Icc s s' → j ∉ D.O → AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j →
      ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10 * max (sc (eB lStar) N) (sc eb N / U) →
      ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U → j ∈ Tadd := by
    intro j u hu hjO hadd hw hv
    rw [hTadd]; unfold tubeCount; rw [Finset.mem_filter]
    refine ⟨?_, u, hu, hw, hv⟩
    exact rp_mem_live _ _ j hjO hadd
  have memSh : ∀ (j : Fin N) (u : ℝ), u ∈ Icc s s' → j ∉ D.O →
      ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10000 * (sc (ehs + eds) N / min 1 U) →
      ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U → j ∈ Tsh := by
    intro j u hu hjO hw hv
    rw [hTsh]; unfold tubeCount; rw [Finset.mem_filter]
    refine ⟨?_, u, hu, hw, hv⟩
    exact rp_mem_live _ _ j hjO trivial
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin N), J = Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc s s', j ∈ H.partners D u i) ∧
      U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U) := ⟨_, rfl⟩
  rw [← hJ]
  have hkind : ∀ (κ : Cls) (j : Fin N), j ∈ Tk κ → j ∈ Tk Cls.primary ∪ Tk Cls.medium ∪ Tk Cls.secondary := by
    intro κ j h
    cases κ <;> first
      | exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      | exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      | exact Finset.mem_union_right _ h
  have hm0 : 0 < min (U ^ (3 / 2 : ℝ)) 1 := lt_min (Real.rpow_pos_of_pos hUpos _) one_pos
  have hm1 : min (U ^ (3 / 2 : ℝ)) 1 ≤ 1 := min_le_right _ _
  have hdsU : 0 ≤ s' - s := by linarith
  have hCL : 0 ≤ CR * logScale N := mul_nonneg hCR.le hL0
  have hjO' : ∀ (j : Fin N) (u : ℝ), j ∈ H.partners D u i → j ∉ D.O := fun j u hj h =>
    (Finset.mem_filter.1 hj).2.1 (Finset.mem_union_left _ h)
  have hW0 : 0 ≤ sc (ehs + eds) N / min 1 U := div_nonneg (hsc0 _) (le_min zero_le_one hUpos.le)
  have hpj : ∀ j ∈ J, ∃ u ∈ Icc s s', j ∈ H.partners D u i ∧
      ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 3 * (H.eHat D t i * (s' - s)) + sc eb N + sc (ebHat (D.kind j)) N ∧
      ‖(ref D.φ D.t₀ u z).2 - (D.bar u j).2‖ ≤ 16 * U := by
    intro j hjJ
    rw [hJ] at hjJ
    obtain ⟨hex, hlo, hhi⟩ := (Finset.mem_filter.1 hjJ).2
    exact hpart j hex hlo hhi
  have hA0 : 0 ≤ H.eHat D t i * (s' - s) := mul_nonneg hê0.le hdsU
  rcases hcase with hII | hI
  · -- short window: the duration is at most `sc ehs / U`, all five tubes are used
    have hsd : s' - s ≤ sc ehs N / U := (le_div_iff₀ hUpos).2 hII
    have hAW : H.eHat D t i * (s' - s) ≤ sc (ehs + eds) N / min 1 U := by
      have h1 : H.eHat D t i * (s' - s) ≤ sc eds N * (sc ehs N / U) :=
        mul_le_mul hE_e hsd hdsU (hsc0 _)
      have h2 : sc eds N * (sc ehs N / U) = sc (ehs + eds) N / U := by
        rw [← mul_div_assoc, rs_sc_mul _ _ _ hN1, add_comm]
      have h3 : sc (ehs + eds) N / U ≤ sc (ehs + eds) N / min 1 U :=
        div_le_div_of_nonneg_left (hsc0 _) (lt_min one_pos hUpos) (min_le_right _ _)
      linarith
    have hcovII : J ⊆ Tk Cls.primary ∪ Tk Cls.medium ∪ Tk Cls.secondary ∪ Tadd ∪ Tsh := by
      refine Finset.subset_iff.2 fun j hjJ => ?_
      obtain ⟨u, hu, hj, hp, hv⟩ := hpj j hjJ
      have hjO := hjO' j u hj
      have hbb := rp_ebHat_bounds N hN1 (D.kind j)
      obtain ⟨hq0, hbq, -⟩ := rp_qfacts hUpos (hsc0 (ebHat (D.kind j)))
      by_cases hadd : AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j
      · have hk := rp_add_kind D j hadd
        have hbm : sc (ebHat (D.kind j)) N = sc (eB lStar) N := by rw [hk]; rfl
        rw [hbm] at hp hbb
        have hM0 : 0 ≤ max (sc (eB lStar) N) (sc eb N / U) := le_max_of_le_left (hsc0 _)
        have hbM : sc eb N ≤ max (sc (eB lStar) N) (sc eb N / U) := hbb.1.trans (le_max_left _ _)
        have hBM : sc (eB lStar) N ≤ max (sc (eB lStar) N) (sc eb N / U) := le_max_left _ _
        by_cases hWM : sc (ehs + eds) N / min 1 U ≤ max (sc (eB lStar) N) (sc eb N / U)
        · have hw : ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10 * max (sc (eB lStar) N) (sc eb N / U) := by
            linarith
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (memAdd j u hu hjO hadd hw hv))
        · have hWM' := not_le.1 hWM
          have hw : ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10000 * (sc (ehs + eds) N / min 1 U) := by
            linarith
          exact Finset.mem_union_right _ (memSh j u hu hjO hw hv)
      · have hbU := hbb.1
        by_cases hWq : sc (ehs + eds) N / min 1 U ≤ min (sc eh0 N) (sc (ebHat (D.kind j)) N / min (U ^ (3 / 2 : ℝ)) 1)
        · have hWh : sc (ehs + eds) N / min 1 U ≤ sc eh0 N := hWq.trans (min_le_left _ _)
          have hWq' : sc (ehs + eds) N / min 1 U ≤ sc (ebHat (D.kind j)) N / min (U ^ (3 / 2 : ℝ)) 1 :=
            hWq.trans (min_le_right _ _)
          have hw : ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10000 * tubeWidth N (sc (ebHat (D.kind j)) N) U := by
            unfold tubeWidth
            refine rp_min5 (hsc0 _) hq0 (le_trans hp ?_) (le_trans hp ?_)
            · linarith [hAW, hWh, hbb.1, hbb.2]
            · linarith [hAW, hWq', hbq, hbb.1]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (hkind _ _ (memK _ j u hu hjO rfl hadd hw hv)))
        · have hWl := not_le.1 hWq
          have hb'W : sc (ebHat (D.kind j)) N ≤ sc (ehs + eds) N / min 1 U :=
            (le_min hbb.2 hbq).trans hWl.le
          have hw : ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10000 * (sc (ehs + eds) N / min 1 U) := by
            linarith
          exact Finset.mem_union_right _ (memSh j u hu hjO hw hv)
    have hc := rp_union_real J (Tk Cls.primary) (Tk Cls.medium) (Tk Cls.secondary) Tadd Tsh hcovII
    linarith [hTk_card Cls.primary, hTk_card Cls.medium, hTk_card Cls.secondary, hTadd_card, hsh_card hII, hCL]
  · -- long window: the duration is at most `sc eh0 / U`, four tubes are used
    have hI1 : (s' - s) * U ≤ sc eh0 N := hI.trans (min_le_left _ _)
    have hI2 : (s' - s) * U ≤ sc eb N / H.eHat D t i := hI.trans (min_le_right _ _)
    have hA0b : H.eHat D t i * (s' - s) ≤ sc eb N / U :=
      (le_div_iff₀ hUpos).2 (by nlinarith [(le_div_iff₀ hê0).1 hI2])
    have hA0h : H.eHat D t i * (s' - s) ≤ sc eh0 N := by
      nlinarith [mul_le_mul_of_nonneg_right hêU hdsU]
    have hcovI : J ⊆ Tk Cls.primary ∪ Tk Cls.medium ∪ Tk Cls.secondary ∪ Tadd ∪ ∅ := by
      refine Finset.subset_iff.2 fun j hjJ => ?_
      obtain ⟨u, hu, hj, hp, hv⟩ := hpj j hjJ
      have hjO := hjO' j u hj
      have hbb := rp_ebHat_bounds N hN1 (D.kind j)
      obtain ⟨hq0, hbq, hbU'⟩ := rp_qfacts hUpos (hsc0 (ebHat (D.kind j)))
      by_cases hadd : AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j
      · have hk := rp_add_kind D j hadd
        have hbm : sc (ebHat (D.kind j)) N = sc (eB lStar) N := by rw [hk]; rfl
        rw [hbm] at hp hbb
        have hM0 : 0 ≤ max (sc (eB lStar) N) (sc eb N / U) := le_max_of_le_left (hsc0 _)
        have hbM : sc eb N ≤ max (sc (eB lStar) N) (sc eb N / U) := hbb.1.trans (le_max_left _ _)
        have hBM : sc (eB lStar) N ≤ max (sc (eB lStar) N) (sc eb N / U) := le_max_left _ _
        have hAM : H.eHat D t i * (s' - s) ≤ max (sc (eB lStar) N) (sc eb N / U) :=
          hA0b.trans (le_max_right _ _)
        have hw : ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10 * max (sc (eB lStar) N) (sc eb N / U) := by
          linarith
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (memAdd j u hu hjO hadd hw hv))
      · have hbU : sc eb N / U ≤ sc (ebHat (D.kind j)) N / min (U ^ (3 / 2 : ℝ)) 1 :=
          (div_le_div_of_nonneg_right hbb.1 hUpos.le).trans hbU'
        have hw : ‖(ref D.φ D.t₀ u z).1 - (D.bar u j).1‖ ≤ 10000 * tubeWidth N (sc (ebHat (D.kind j)) N) U := by
          unfold tubeWidth
          refine rp_min5 (hsc0 _) hq0 (le_trans hp ?_) (le_trans hp ?_)
          · linarith [hA0h, hbb.1, hbb.2]
          · linarith [hA0b, hbU, hbq, hbb.1]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hkind _ _ (memK _ j u hu hjO rfl hadd hw hv)))
    have hc := rp_union_real J (Tk Cls.primary) (Tk Cls.medium) (Tk Cls.secondary) Tadd ∅ hcovI
    linarith [hTk_card Cls.primary, hTk_card Cls.medium, hTk_card Cls.secondary, hTadd_card, hEq0, hCL]

end ChaosF.Proofs
