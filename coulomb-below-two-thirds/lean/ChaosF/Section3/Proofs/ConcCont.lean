module

public import ChaosF.Section3.MixedDefs
public import ChaosF.Section3.Proofs.RegBasicSum
public import ChaosF.Section3.Proofs.HistoryCont

/-! # Part F, Section 3: continuity of `Y` along a history and the prefix counting function (prefix `cc_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

section Cont
variable (D : Block N) (H : Entries N)

lemma cc_Y_contOn (hD : D.Physical T pad f) (hN : 2 ≤ N) (hH : H.IsHistory D) :
    ContinuousOn (fun t => H.Y D t) (Icc 0 D.tf) := by
  have hsum : ContinuousOn (fun t => ∑ j, H.A D t j) (Icc 0 D.tf) :=
    continuousOn_finsetSum _ fun j _ => A_contOn D hD hN H hH.range j
  exact hsum.congr fun t ht => (rg_sum_A_eq_Y D hD hN H hH.range ht).symm

lemma cc_Y_zero : H.Y D 0 = 0 := by
  unfold Entries.Y
  simp

/-- The number of entries made at time `≤ t`, as the least index whose entry is strictly after `t` (or the length). -/
noncomputable def cc_cnt (t : ℝ) : ℕ := sInf {i : ℕ | H.len ≤ i ∨ t < H.time i}

lemma cc_cnt_le (t : ℝ) : cc_cnt H t ≤ H.len := by
  unfold cc_cnt
  exact Nat.sInf_le (Or.inl le_rfl)

lemma cc_cnt_lt (t : ℝ) (i : ℕ) (hi : i < cc_cnt H t) : i < H.len ∧ H.time i ≤ t := by
  unfold cc_cnt at hi
  have h := Nat.notMem_of_lt_sInf hi
  simp only [Set.mem_setOf_eq, not_or, not_lt] at h
  exact ⟨h.1 |> fun h1 => by omega, h.2⟩

lemma cc_cnt_gt (t : ℝ) (hlt : cc_cnt H t < H.len) : t < H.time (cc_cnt H t) := by
  unfold cc_cnt at hlt ⊢
  have hm := Nat.sInf_mem (s := {i : ℕ | H.len ≤ i ∨ t < H.time i}) ⟨H.len, Or.inl le_rfl⟩
  simp only [Set.mem_setOf_eq] at hm
  rcases hm with h | h
  · omega
  · exact h

lemma cc_cnt_le_of (t : ℝ) (N₁ : ℕ) (hN₁ : N₁ ≤ H.len) (hT : N₁ < H.len → t < H.time N₁) :
    cc_cnt H t ≤ N₁ := by
  by_cases h : N₁ < H.len
  · unfold cc_cnt
    exact Nat.sInf_le (Or.inr (hT h))
  · have : N₁ = H.len := by omega
    rw [this]
    exact cc_cnt_le H t

lemma cc_before_mono {n m : ℕ} (h : n ≤ m) : H.before D n ⊆ H.before D m := by
  intro x hx
  unfold Entries.before at hx ⊢
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
  rcases hx with hx | ⟨i, hi, hxi⟩
  · exact Or.inl hx
  · exact Or.inr ⟨i, by omega, hxi⟩

/-- The prefix of the count function is a current set at time `t`. -/
lemma cc_current_cnt (hH : H.IsHistory D) {t : ℝ} (ht : t ∈ Icc 0 D.tf) : H.Current D (cc_cnt H t) t := by
  refine ⟨cc_cnt_le H t, ht.1, ht.2, fun i hi => (cc_cnt_lt H t i hi).2, fun hlt => (cc_cnt_gt H t hlt).le⟩

/-- Left continuity: a continuous function bounded by `b` strictly before `s > 0` is bounded by `b` at `s`. -/
lemma cc_left_bound {g : ℝ → ℝ} {T' s b : ℝ} (hg : ContinuousOn g (Icc 0 T')) (hs : 0 < s) (hsT : s ≤ T')
    (h : ∀ t ∈ Ico 0 s, g t ≤ b) : g s ≤ b := by
  have hcl : s ∈ closure (Ico 0 s) := by
    rw [closure_Ico hs.ne]
    exact ⟨hs.le, le_rfl⟩
  have hsub : Ico 0 s ⊆ Icc 0 T' := fun t ht => ⟨ht.1, ht.2.le.trans hsT⟩
  have hgs : ContinuousWithinAt g (Ico 0 s) s :=
    (hg s ⟨hs.le, hsT⟩).mono hsub
  exact ContinuousWithinAt.closure_le hcl hgs continuousWithinAt_const h

/-- **Continuity induction for `Y`.** If the prefixes whose count is at most `k` satisfy `Y ≤ c₀` below `K₀`, then `Y ≤ c₀` up to `T'`. -/
theorem cc_cont_Y (hcont : ContinuousOn (fun t => H.Y D t) (Icc 0 D.tf)) (k K0 c₀ : ℝ) (hK0 : 0 < K0) (hc₀ : 0 ≤ c₀)
    (hc₀K : c₀ < K0)
    (hreach : ∀ t ∈ Icc 0 D.tf, ((H.before D (cc_cnt H t)).card : ℝ) ≤ k → H.Y D t ≤ K0 → H.Y D t ≤ c₀)
    (N₁ : ℕ) (hN₁ : N₁ ≤ H.len) (hcard : ((H.before D N₁).card : ℝ) ≤ k) (T' : ℝ) (hT' : T' ∈ Icc 0 D.tf)
    (hT : N₁ < H.len → T' ≤ H.time N₁) : H.Y D T' ≤ c₀ := by
  have hcont' : ContinuousOn (fun t => H.Y D t) (Icc 0 T') := hcont.mono (Icc_subset_Icc le_rfl hT'.2)
  have hpre : ∀ t ∈ Icc 0 T', t < T' → H.Y D t < K0 → H.Y D t ≤ c₀ := by
    intro t ht htT hY
    have htf : t ∈ Icc 0 D.tf := ⟨ht.1, ht.2.trans hT'.2⟩
    have hc : cc_cnt H t ≤ N₁ := cc_cnt_le_of H t N₁ hN₁ fun h => lt_of_lt_of_le htT (hT h)
    have hcard' : ((H.before D (cc_cnt H t)).card : ℝ) ≤ k :=
      le_trans (by exact_mod_cast Finset.card_le_card (cc_before_mono D H hc)) hcard
    exact hreach t htf hcard' hY.le
  set E := Icc 0 T' ∩ (fun t => H.Y D t) ⁻¹' Ici K0 with hE
  have hEc : IsClosed E := hcont'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hBdd : BddBelow E := ⟨0, fun x hx => hx.1.1⟩
  have hlt : ∀ t ∈ Icc 0 T', H.Y D t < K0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨t0, ht0, hY0⟩ := hcon
    have hEne : E.Nonempty := ⟨t0, ht0, hY0⟩
    have hmem : sInf E ∈ E := hEc.csInf_mem hEne hBdd
    have hsT : sInf E ≤ T' := hmem.1.2
    have hs0 : 0 ≤ sInf E := hmem.1.1
    have hYs : K0 ≤ H.Y D (sInf E) := hmem.2
    have hspos : 0 < sInf E := by
      rcases hs0.lt_or_eq with h | h
      · exact h
      · exfalso
        have h0 : H.Y D (sInf E) = 0 := by rw [← h]; exact cc_Y_zero D H
        linarith
    have hbd : H.Y D (sInf E) ≤ c₀ := by
      apply cc_left_bound hcont' hspos hsT
      intro t ht
      have htI : t ∈ Icc 0 T' := ⟨ht.1, ht.2.le.trans hsT⟩
      have hYt : H.Y D t < K0 := by
        by_contra h
        push_neg at h
        have : sInf E ≤ t := csInf_le hBdd ⟨htI, h⟩
        exact absurd this (not_le.2 ht.2)
      exact hpre t htI (lt_of_lt_of_le ht.2 hsT) hYt
    linarith
  rcases hT'.1.lt_or_eq with hpos | hzero
  · exact cc_left_bound hcont' hpos le_rfl (fun t ht => hpre t ⟨ht.1, ht.2.le⟩ ht.2 (hlt t ⟨ht.1, ht.2.le⟩))
  · rw [← hzero, cc_Y_zero D H]
    exact hc₀

end Cont

end ChaosF.Proofs
