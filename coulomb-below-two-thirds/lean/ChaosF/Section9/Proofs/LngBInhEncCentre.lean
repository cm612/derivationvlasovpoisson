module

public import ChaosF.Section9.Proofs.LngBInhEncData
public import ChaosF.Section3.Proofs.EncLevel

/-! # Part F, Section 9: the sparse level near an encounter centre (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open S9 Set Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma lngB_inh_enc_cur_exists {D : Block N} {H : Entries N} (hh : IsHistory D H)
    {α : ℕ} (ha : α < H.len) {s : ℝ} (hs₀ : 0 ≤ s) (hs : s < H.time α) :
    ∃ n' ≤ α, Current D H n' s ∧
      ∀ i ∈ before D H α, entry D H i ≤ s → i ∈ before D H n' := by
  have hex : ∃ k, s < H.time k ∧ k ≤ α := ⟨α, hs, le_rfl⟩
  let n' := Nat.find hex
  have hspec := Nat.find_spec hex
  have hsD : s ∈ Icc 0 D.tf := ⟨hs₀, hs.le.trans (hh.range α ha).2⟩
  have hn : n' ≤ α := hspec.2
  refine ⟨n', hn, ⟨hn.trans ha.le, hs₀, hsD.2, ?_, fun _ => hspec.1.le⟩, ?_⟩
  · intro k hk
    exact le_of_not_gt fun h => Nat.find_min hex hk ⟨h, hk.le.trans hn⟩
  · intro i _hi hei
    have hic := (lngB_mem_cur D H i hsD).mpr hei
    simp only [cur, before, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_range] at hic ⊢
    rcases hic with hO | ⟨k, ⟨hk, ht⟩, hg⟩
    · exact Or.inl hO
    · have hkn : k < n' := lt_of_not_ge fun h =>
        (not_le_of_gt hspec.1) ((hh.mono n' k h hk).trans ht)
      exact Or.inr ⟨k, lt_min hkn hk, hg⟩

/-- The positivity facts of the parameters at the scale `N ≥ 2`. -/
lemma lngB_inh_enc_par_pos (D : Block N) (hN : 2 ≤ N) :
    0 < (par D).Wr ∧ 0 < (par D).H ∧ 0 ≤ (par D).R1 N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨Real.rpow_pos_of_pos hNpos _, Real.rpow_pos_of_pos hNpos _, ?_⟩
  exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

/-- The level at the triggering centre is at most `Wr` before the entry `α`, when `j_α` is not marked. -/
lemma lngB_inh_enc_centre_at_mark {D : Block N} {H : Entries N} (hH : IsHistory D H) (_hD : Physical D T pad f) (hN : 2 ≤ N)
    (hL : 3 ≤ logScale N ^ 2) {α : ℕ} (hα : α < H.len) {jα : Fin N} (hMk : ¬ Marked D H α (H.time α) jα) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u < H.time α) :
    Sparse.level (par D) (before D H α) (entry D H) D.γ u (Sparse.mark (par D).H 0 0 (D.γ 0 jα)) ≤ (par D).Wr := by
  obtain ⟨hWr, hH0, hR1⟩ := lngB_inh_enc_par_pos D hN
  have hH0' : (par D).H ≠ 0 := hH0.ne'
  have hL2 : 0 < logScale N ^ 2 := by linarith
  rw [level_eq]
  apply csSup_le ⟨(par D).Wr, Or.inl (Or.inl rfl)⟩
  intro r hr
  rcases hr with (hr | ⟨V, c, hc, rfl⟩) | ⟨V, a, c, hc, rfl⟩
  · exact le_of_eq (Set.mem_singleton_iff.1 hr)
  · -- first family: a crowded centre `c` with `V ≤ R₁`
    obtain ⟨hsize, hV1, hlat, t', ht', hcrowd⟩ := hc
    have hV0 : 0 ≤ V := by
      obtain ⟨l, hl, -⟩ := hsize
      rw [hl]
      exact mul_nonneg (by positivity) hWr.le
    by_cases h : ‖Sparse.mark (par D).H 0 0 (D.γ 0 jα) - c‖ ≤ 10000 * V
    · exfalso
      obtain ⟨n', hn', hcur, hincl⟩ := lngB_inh_enc_cur_exists hH hα (le_trans ht'.1 le_rfl) (lt_of_le_of_lt ht'.2 hu)
      apply hMk
      refine ⟨n', hn', t', ht'.2.trans hu.le, hcur, V, c, hsize, hlat, Or.inl ⟨hV1, ?_, h⟩⟩
      have hsub : Sparse.members (before D H α) (entry D H) t' ⊆ before D H n' :=
        fun i hi => hincl i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2
      have := ec_near_card_le hsub (par D).H 0 t' (10 * V) c (D.γ t')
      exact hcrowd.trans (by exact_mod_cast this)
    · have h' := lt_of_not_ge h
      linarith
  · -- second family: the centre `c` crowded on the slab from `a = n H_V`
    obtain ⟨hsize, hR5, hlat, ⟨n, hn⟩, t', ht', ht'u, hcrowd⟩ := hc
    subst hn
    have hV0 : 0 ≤ V := by
      obtain ⟨l, hl, -⟩ := hsize
      rw [hl]
      exact mul_nonneg (by positivity) hWr.le
    have hHV : 0 ≤ (par D).HV N V := by
      show 0 ≤ (par D).H * min 1 ((par D).R1 N / V)
      exact mul_nonneg hH0.le (le_min zero_le_one (div_nonneg hR1 hV0))
    have ha0 : 0 ≤ (n : ℝ) * (par D).HV N V := mul_nonneg (Nat.cast_nonneg n) hHV
    have ht0 : 0 ≤ t' := ha0.trans ht'.1
    by_cases h : ‖Sparse.mark ((par D).HV N V) ((n : ℝ) * (par D).HV N V) 0 (D.γ 0 jα) - c‖ ≤
        10000 * logScale N ^ 2 * V
    · exfalso
      obtain ⟨n', hn', hcur, hincl⟩ := lngB_inh_enc_cur_exists hH hα ht0 (lt_of_le_of_lt ht'u hu)
      apply hMk
      refine ⟨n', hn', t', ht'u.trans hu.le, hcur, V, c, hsize, hlat, Or.inr ⟨hR5, n, ⟨ht', ?_, h⟩⟩⟩
      have hsub : Sparse.members (before D H α) (entry D H) t' ⊆ before D H n' :=
        fun i hi => hincl i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2
      have := ec_near_card_le hsub ((par D).HV N V) ((n : ℝ) * (par D).HV N V) t' (Sparse.bigRadius N V) c (D.γ t')
      exact hcrowd.trans (by exact_mod_cast this)
    · have h' := lt_of_not_ge h
      have hw := ec_w_eq (HV := (par D).HV N V) (a := (n : ℝ) * (par D).HV N V) hH0' (D.γ 0 jα)
      rw [hw]
      have hq : (par D).HV N V / (par D).H = min 1 ((par D).R1 N / V) := HV_div (par D) V hH0
      have hq0 : 0 ≤ (par D).HV N V / (par D).H := by
        rw [hq]
        exact le_min zero_le_one (div_nonneg hR1 hV0)
      have hbig : 10 * V < ‖Sparse.mark ((par D).HV N V) ((n : ℝ) * (par D).HV N V) 0 (D.γ 0 jα) - c‖ /
          (1000 * logScale N ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      have hneg : V - ‖Sparse.mark ((par D).HV N V) ((n : ℝ) * (par D).HV N V) 0 (D.γ 0 jα) - c‖ /
          (1000 * logScale N ^ 2) ≤ 0 := by linarith
      have hprod := mul_nonpos_iff.2 (Or.inl ⟨hq0, hneg⟩)
      linarith

/-- The level before the entry `α` is at most `2 Wr` on the ball of radius `10 Wr` about the triggering centre. -/
lemma lngB_inh_enc_centre {D : Block N} {H : Entries N} (hH : IsHistory D H) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (hL : 3 ≤ logScale N ^ 2) {c C₁ : ℝ} {m : ℕ} (hA : (par D).Admissible N c C₁ m)
    {α : ℕ} (hα : α < H.len) {jα : Fin N} (hMk : ¬ Marked D H α (H.time α) jα) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u < H.time α) {z : Phase} (hz : ‖z - Sparse.mark (par D).H 0 0 (D.γ 0 jα)‖ ≤ 10 * (par D).Wr) :
    Sparse.level (par D) (before D H α) (entry D H) D.γ u z ≤ 2 * (par D).Wr := by
  obtain ⟨hWr, hH0, -⟩ := lngB_inh_enc_par_pos D hN
  have ht : u ≤ 2 * (par D).H := (hu.le.trans (hH.range α hα).2).trans hD.range.2
  have hlip := sl_lip (par D) (before D H α) (entry D H) D.γ c C₁ m hA hN hL u ht z
    (Sparse.mark (par D).H 0 0 (D.γ 0 jα))
  have hcen := lngB_inh_enc_centre_at_mark hH hD hN hL hα hMk hu0 hu
  have h1 := (abs_sub_le_iff.1 hlip).1
  linarith

end ChaosF.Proofs
