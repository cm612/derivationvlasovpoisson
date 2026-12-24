module

public import ChaosF.Section3.Proofs.SparseLevel
public import ChaosF.Section3.RegularDefs

/-! # Part F, Section 3: the level of the encounter test before its entry (prefix `ec_`)

For `u < t_α`, the level `K_u` of the sparse family with the set `before α` is at most `Wr` at the triggering centre
`c_{j_α}` (no crowding by ¬`Marked`), and at most `2 Wr` on the ball of radius `10 Wr` (Lipschitz bound `sl_lip`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- Monotonicity of the near sets in the set `A`. -/
lemma ec_near_card_le {A B : Finset (Fin N)} (h : A ⊆ B) (H a t ρ : ℝ) (c : Phase) (Z : Config N) :
    (Sparse.near A H a t ρ c Z).card ≤ (Sparse.near B H a t ρ c Z).card :=
  Finset.card_le_card (fun i hi => by
    unfold Sparse.near at hi ⊢
    exact Finset.mem_filter.2 ⟨h (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩)

/-- The entry of a label not omitted is attained at an entry containing it, when it is at most a time `s ≤ tf`. -/
lemma ec_entry_witness {D : Block N} {H : Entries N} (hD : D.Physical T pad f) {x : Fin N}
    (hxO : x ∉ D.O) {s : ℝ} (hle : H.entry D x ≤ s) (hs : s ≤ D.tf) :
    ∃ k, k < H.len ∧ x ∈ D.grp (H.rep k) ∧ H.time k ≤ s := by
  unfold Entries.entry at hle
  rw [if_neg hxO] at hle
  have hfin : ({D.tf + 1} ∪ {t | ∃ i < H.len, x ∈ D.grp (H.rep i) ∧ t = H.time i} : Set ℝ).Finite := by
    apply Set.Finite.union (Set.finite_singleton _)
    apply ((Set.finite_Iio H.len).image H.time).subset
    rintro t ⟨i, hi, -, rfl⟩
    exact ⟨i, hi, rfl⟩
  have hne : ({D.tf + 1} ∪ {t | ∃ i < H.len, x ∈ D.grp (H.rep i) ∧ t = H.time i} : Set ℝ).Nonempty :=
    ⟨D.tf + 1, Set.mem_union_left _ (Set.mem_singleton _)⟩
  have hmem := hne.csInf_mem hfin
  rcases hmem with h | h
  · rw [Set.mem_singleton_iff] at h
    linarith [hD.range.2]
  · obtain ⟨k, hk, hxk, hkt⟩ := h
    exact ⟨k, hk, hxk, by rw [← hkt]; exact hle⟩

/-- The entries made by the time `s < t_α`: an index `n' ≤ α` with `Current n' s`, containing the set `before α` at the times `≤ s`. -/
lemma ec_cur_exists {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) {α : ℕ}
    (hα : α < H.len) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < H.time α) :
    ∃ n' ≤ α, H.Current D n' s ∧ ∀ i ∈ H.before D α, H.entry D i ≤ s → i ∈ H.before D n' := by
  have hex : ∃ k, s < H.time k ∧ k ≤ α := ⟨α, hs, le_rfl⟩
  have hspec := Nat.find_spec hex
  have hn'α : Nat.find hex ≤ α := hspec.2
  have hmin : ∀ k < Nat.find hex, ¬ (s < H.time k ∧ k ≤ α) := fun k hk => Nat.find_min hex hk
  refine ⟨Nat.find hex, hn'α, ?_, ?_⟩
  · unfold Entries.Current
    refine ⟨by omega, hs0, ?_, ?_, ?_⟩
    · exact (lt_of_lt_of_le hs (hH.range α hα).2).le
    · intro i hi
      by_contra hc
      push_neg at hc
      exact hmin i hi ⟨hc, hi.le.trans hn'α⟩
    · intro _
      exact hspec.1.le
  · intro i hi hle
    by_cases hiO : i ∈ D.O
    · unfold Entries.before
      exact Finset.mem_union_left _ hiO
    · obtain ⟨k', hk'len, hik', hk't⟩ := ec_entry_witness hD hiO hle (hs.le.trans (hH.range α hα).2)
      have hk'n : k' < Nat.find hex := by
        by_contra hc
        push_neg at hc
        have h1 := hH.mono (Nat.find hex) k' hc hk'len
        linarith [hspec.1, hk't]
      unfold Entries.before
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k', Finset.mem_range.2 (lt_min hk'n hk'len), hik'⟩)

/-- The positivity facts of the parameters at the scale `N ≥ 2`. -/
lemma ec_par_pos (D : Block N) (hN : 2 ≤ N) :
    0 < D.par.Wr ∧ 0 < D.par.H ∧ 0 ≤ D.par.R1 N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨Real.rpow_pos_of_pos hNpos _, Real.rpow_pos_of_pos hNpos _, ?_⟩
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- The two marks of the centre of the second family coincide: `T_a` of the centre is the mark with `a`. -/
lemma ec_w_eq {H HV a : ℝ} (hH : H ≠ 0) (z0 : Phase) :
    ((HV)⁻¹ • (H • (Sparse.mark H 0 0 z0).1 + a • (Sparse.mark H 0 0 z0).2), (Sparse.mark H 0 0 z0).2) =
      Sparse.mark HV a 0 z0 := by
  refine Prod.ext ?_ ?_
  · simp [Sparse.mark, smul_inv_smul₀ hH, sub_neg_eq_add, neg_smul]
  · simp [Sparse.mark]

/-- The level at the triggering centre is at most `Wr` before the entry `α`, when `j_α` is not marked. -/
lemma ec_level_centre {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (hL : 3 ≤ logScale N ^ 2) {α : ℕ} (hα : α < H.len) {jα : Fin N} (hMk : ¬ H.Marked D α (H.time α) jα) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u < H.time α) :
    Sparse.level D.par (H.before D α) (H.entry D) D.γ u (Sparse.mark D.par.H 0 0 (D.γ 0 jα)) ≤ D.par.Wr := by
  obtain ⟨hWr, hH0, hR1⟩ := ec_par_pos D hN
  have hH0' : D.par.H ≠ 0 := hH0.ne'
  have hL2 : 0 < logScale N ^ 2 := by linarith
  rw [level_eq]
  apply csSup_le ⟨D.par.Wr, Or.inl (Or.inl rfl)⟩
  intro r hr
  rcases hr with (hr | ⟨V, c, hc, rfl⟩) | ⟨V, a, c, hc, rfl⟩
  · exact le_of_eq (Set.mem_singleton_iff.1 hr)
  · -- first family: a crowded centre `c` with `V ≤ R₁`
    obtain ⟨hsize, hV1, hlat, t', ht', hcrowd⟩ := hc
    have hV0 : 0 ≤ V := by
      obtain ⟨l, hl, -⟩ := hsize
      rw [hl]
      exact mul_nonneg (by positivity) hWr.le
    by_cases h : ‖Sparse.mark D.par.H 0 0 (D.γ 0 jα) - c‖ ≤ 10000 * V
    · exfalso
      obtain ⟨n', hn', hcur, hincl⟩ := ec_cur_exists hH hD hα (le_trans ht'.1 le_rfl) (lt_of_le_of_lt ht'.2 hu)
      apply hMk
      refine ⟨n', hn', t', ht'.2.trans hu.le, hcur, V, c, hsize, hlat, Or.inl ⟨hV1, ?_, h⟩⟩
      have hsub : Sparse.members (H.before D α) (H.entry D) t' ⊆ H.before D n' :=
        fun i hi => hincl i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2
      have := ec_near_card_le hsub D.par.H 0 t' (10 * V) c (D.γ t')
      exact hcrowd.trans (by exact_mod_cast this)
    · push_neg at h
      linarith
  · -- second family: the centre `c` crowded on the slab from `a = n H_V`
    obtain ⟨hsize, hR5, hlat, ⟨n, hn⟩, t', ht', ht'u, hcrowd⟩ := hc
    subst hn
    have hV0 : 0 ≤ V := by
      obtain ⟨l, hl, -⟩ := hsize
      rw [hl]
      exact mul_nonneg (by positivity) hWr.le
    have hHV : 0 ≤ D.par.HV N V := by
      show 0 ≤ D.par.H * min 1 (D.par.R1 N / V)
      exact mul_nonneg hH0.le (le_min zero_le_one (div_nonneg hR1 hV0))
    have ha0 : 0 ≤ (n : ℝ) * D.par.HV N V := mul_nonneg (Nat.cast_nonneg n) hHV
    have ht0 : 0 ≤ t' := ha0.trans ht'.1
    by_cases h : ‖Sparse.mark (D.par.HV N V) ((n : ℝ) * D.par.HV N V) 0 (D.γ 0 jα) - c‖ ≤
        10000 * logScale N ^ 2 * V
    · exfalso
      obtain ⟨n', hn', hcur, hincl⟩ := ec_cur_exists hH hD hα ht0 (lt_of_le_of_lt ht'u hu)
      apply hMk
      refine ⟨n', hn', t', ht'u.trans hu.le, hcur, V, c, hsize, hlat, Or.inr ⟨hR5, n, ⟨ht', ?_, h⟩⟩⟩
      have hsub : Sparse.members (H.before D α) (H.entry D) t' ⊆ H.before D n' :=
        fun i hi => hincl i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2
      have := ec_near_card_le hsub (D.par.HV N V) ((n : ℝ) * D.par.HV N V) t' (Sparse.bigRadius N V) c (D.γ t')
      exact hcrowd.trans (by exact_mod_cast this)
    · push_neg at h
      have hw := ec_w_eq (HV := D.par.HV N V) (a := (n : ℝ) * D.par.HV N V) hH0' (D.γ 0 jα)
      rw [hw]
      have hq : D.par.HV N V / D.par.H = min 1 (D.par.R1 N / V) := HV_div D.par V hH0
      have hq0 : 0 ≤ D.par.HV N V / D.par.H := by
        rw [hq]
        exact le_min zero_le_one (div_nonneg hR1 hV0)
      have hbig : 10 * V < ‖Sparse.mark (D.par.HV N V) ((n : ℝ) * D.par.HV N V) 0 (D.γ 0 jα) - c‖ /
          (1000 * logScale N ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      have hneg : V - ‖Sparse.mark (D.par.HV N V) ((n : ℝ) * D.par.HV N V) 0 (D.γ 0 jα) - c‖ /
          (1000 * logScale N ^ 2) ≤ 0 := by linarith
      have hprod := mul_nonpos_iff.2 (Or.inl ⟨hq0, hneg⟩)
      linarith

/-- The level before the entry `α` is at most `2 Wr` on the ball of radius `10 Wr` about the triggering centre. -/
lemma ec_level {D : Block N} {H : Entries N} (hH : H.IsHistory D) (hD : D.Physical T pad f) (hN : 2 ≤ N)
    (hL : 3 ≤ logScale N ^ 2) {c C₁ : ℝ} {m : ℕ} (hA : D.par.Admissible N c C₁ m)
    {α : ℕ} (hα : α < H.len) {jα : Fin N} (hMk : ¬ H.Marked D α (H.time α) jα) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u < H.time α) {z : Phase} (hz : ‖z - Sparse.mark D.par.H 0 0 (D.γ 0 jα)‖ ≤ 10 * D.par.Wr) :
    Sparse.level D.par (H.before D α) (H.entry D) D.γ u z ≤ 2 * D.par.Wr := by
  obtain ⟨hWr, hH0, -⟩ := ec_par_pos D hN
  have ht : u ≤ 2 * D.par.H := (hu.le.trans (hH.range α hα).2).trans hD.range.2
  have hlip := sl_lip D.par (H.before D α) (H.entry D) D.γ c C₁ m hA hN hL u ht z
    (Sparse.mark D.par.H 0 0 (D.γ 0 jα))
  have hcen := ec_level_centre hH hD hN hL hα hMk hu0 hu
  have h1 := (abs_sub_le_iff.1 hlip).1
  linarith

end ChaosF.Proofs
