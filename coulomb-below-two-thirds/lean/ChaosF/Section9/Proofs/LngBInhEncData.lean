module

public import ChaosF.Section9.Proofs.LngBInhEncounter
public import ChaosF.Section9.Proofs.LngBInhEncSep
public import ChaosF.Section9.Proofs.LngBMembers
public import ChaosF.Section9.Proofs.LngAClosed

/-! # Part F, Section 9: separated centres for the encounter entries (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set Classical

lemma lngB_inh_enc_grp_before {N : ℕ} {D : Block N} {H : Entries N}
    {a n : ℕ} (ha : a < H.len) (han : a < n) {i : Fin N}
    (hi : i ∈ grp D (H.rep a)) : i ∈ before D H n :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_range.mpr (lt_min han ha), hi⟩)

lemma lngB_inh_enc_grp_new {N : ℕ} {D : Block N} {H : Entries N}
    (hh : IsHistory D H) (hO : Closed D D.O) {a : ℕ} (ha : a < H.len)
    {i : Fin N} (hi : i ∈ grp D (H.rep a)) : i ∉ before D H a := by
  intro hb
  exact hh.new a ha (lngA_before_closed D H hO a i hb (lngA_mem_grp_symm D hi))

lemma lngB_inh_enc_entry_before {N : ℕ} {D : Block N} {H : Entries N}
    (hh : IsHistory D H) {a : ℕ} (ha : a < H.len) {i : Fin N}
    (hi : i ∈ before D H a) : entry D H i ≤ H.time a := by
  apply (lngB_mem_cur D H i (hh.range a ha)).mp
  simp only [before, cur, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_range] at hi ⊢
  rcases hi with h | ⟨k, hk, h⟩
  · exact Or.inl h
  · have hk' := (lt_min_iff.mp hk).2
    exact Or.inr ⟨k, ⟨hk', hh.mono k a (lt_min_iff.mp hk).1.le ha⟩, h⟩

lemma lngB_inh_enc_entry_group {N : ℕ} {D : Block N} {H : Entries N}
    (hh : IsHistory D H) (hO : Closed D D.O) {a : ℕ} (ha : a < H.len)
    {i : Fin N} (hi : i ∈ grp D (H.rep a)) : H.time a ≤ entry D H i := by
  have hnew := lngB_inh_enc_grp_new hh hO ha hi
  have hiO : i ∉ D.O := fun h => hnew (Finset.mem_union_left _ h)
  by_contra! h
  have ht := h.le.trans (hh.range a ha).2
  have hlt := (lngB_entry_lt_iff D H i ht hiO).mpr
    (fun k hk hg => h.trans_le (hh.mono a k
      (le_of_not_gt fun hka => hnew (lngB_inh_enc_grp_before hk hka hg)) hk))
  exact (lt_irrefl _ hlt)

theorem lngB_inh_enc_disj_ne {N : ℕ} {D : Block N} {H : Entries N}
    (hh : IsHistory D H) (hO : Closed D D.O) (hN : 2 ≤ N)
    {a b : ℕ} (hne : a ≠ b) (ha : a < H.len) (hb : b < H.len) {i j : Fin N}
    (hi : i ∈ grp D (H.rep a)) (hj : j ∈ grp D (H.rep b)) :
    100 * sc xr N ≤ ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 i) -
      Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · apply lngB_inh_enc_sep D hN
    intro h
    exact lngB_inh_enc_grp_new hh hO hb hj
      (lngA_before_closed D H hO b i (lngB_inh_enc_grp_before ha hab hi) h)
  · rw [norm_sub_rev]
    apply lngB_inh_enc_sep D hN
    intro h
    exact lngB_inh_enc_grp_new hh hO ha hi
      (lngA_before_closed D H hO a j (lngB_inh_enc_grp_before hb hba hj) h)

theorem lngB_inh_enc_data {N : ℕ} (D : Block N) (H : Entries N) (hN : 2 ≤ N)
    (hh : IsHistory D H) {T pad : ℝ} {f : ℝ → Phase → ℝ} (hD : Physical D T pad f)
    (hfree : ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j →
      ‖Sparse.mark (sc xT N) 0 u (D.γ u j) - Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ ≤ sc xr N / 100) :
    ∃ J : ℕ → Fin N, ∀ α < H.len, ByEncounter D H α →
      J α ∈ grp D (H.rep α) ∧
      (∀ i ∈ before D H α, 10 * sc xr N <
        ‖Sparse.mark (sc xT N) 0 (entry D H i) (D.γ (entry D H i) i) -
          Sparse.mark (sc xT N) 0 0 (D.γ 0 (J α))‖) ∧
      ∃ i ∈ before D H α, ‖Sparse.mark (sc xT N) 0 (H.time α) (D.γ (H.time α) i) -
        Sparse.mark (sc xT N) 0 0 (D.γ 0 (J α))‖ ≤ 5 * sc xr N := by
  have hO := hD.omitted
  have hwit (α : ℕ) : ∃ j : Fin N, α < H.len → ByEncounter D H α →
      j ∈ grp D (H.rep α) ∧ j ∉ before D H α ∧
        ∃ i ∈ before D H α, D.r (H.time α) i j ≤ sc (xT + xr) N ∧ D.w (H.time α) i j ≤ sc xr N := by
    by_cases h : α < H.len ∧ ByEncounter D H α
    · obtain ⟨j, hj⟩ := lngB_inh_encounter_witness hh hO h.1 h.2
      exact ⟨j, fun _ _ => hj⟩
    · exact ⟨H.rep α, fun ha he => (h ⟨ha, he⟩).elim⟩
  choose J hJ using hwit
  refine ⟨J, fun α ha he => ?_⟩
  obtain ⟨hj, hj', i, hi, hr, hw⟩ := hJ α ha he
  have ht := hh.range α ha
  have hW : 0 ≤ sc xr N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hW' : sc xr N / 100 ≤ sc xr N := by linarith
  refine ⟨hj, ?_, i, hi, ?_⟩
  · intro l hl
    have hnot : J α ∉ grp D l := fun h => hj' (lngA_before_closed D H hO α l hl h)
    have hu : entry D H l ∈ Icc 0 D.tf :=
      ⟨lngA_entry_nonneg D hD.range.1 H hh.range l, (lngB_inh_enc_entry_before hh ha hl).trans ht.2⟩
    exact lngB_inh_enc_zero D hN l (J α) hnot _ ((hfree _ hu l le_rfl).trans hW')
  · exact lngB_inh_enc_one D hN i (J α) _
      ((hfree _ ht (J α) (lngB_inh_enc_entry_group hh hO ha hj)).trans hW') hr hw ht.1
      (ht.2.trans hD.range.2)

end ChaosF.Proofs
