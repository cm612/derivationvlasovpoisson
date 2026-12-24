module

public import ChaosF.Section3.Proofs.RegPiece

/-! # Part F, Section 3: the regular partners of a label over an interval (FILE 6, prefix `rc_`, part 5)

The piece count `rc_piece` controls a window of length at most `hi / U`. Here a general interval `[t₁, t₂]` is cut into
windows of that length, which gives a count proportional to `1 + (t₂ - t₁) U / hi`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- Splitting an interval: the count over `[a, b]` is at most the sum of the counts over `[a, m]` and `[m, b]`. -/
lemma rc_split {N : ℕ} (p : ℝ → Fin N → Prop) (V : Fin N → Prop) [DecidablePred V] (a m b : ℝ)
    (hm1 : a ≤ m) (hm2 : m ≤ b) :
    (Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc a b, p u j) ∧ V j)).card ≤
      (Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc a m, p u j) ∧ V j)).card +
      (Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc m b, p u j) ∧ V j)).card := by
  have hsub : Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc a b, p u j) ∧ V j) ⊆
      Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc a m, p u j) ∧ V j) ∪
        Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc m b, p u j) ∧ V j) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨-, ⟨u, hu, hp⟩, hV⟩ := hj
    rcases le_total u m with h | h
    · apply Finset.mem_union_left
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨u, ⟨hu.1, h⟩, hp⟩, hV⟩
    · apply Finset.mem_union_right
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ⟨u, ⟨h, hu.2⟩, hp⟩, hV⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- **Counting over an interval** (`rc_count`): for `0 ≤ t₁ ≤ t₂ ≤ t`, the regular partners of `i` in the band of
relative velocity `[U, 2U]` met during `[t₁, t₂]` number at most `C L (1 + (t₂ - t₁) U / hi)`. -/
theorem rc_count (T pad Cf cf : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ m₀ : ℕ, ∀ CR : ℝ, 0 < CR → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → ∀ D : Block N, D.Physical T pad f →
      D.tf < pad → D.m₀ = m₀ → RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O →
      ∀ H : Entries N, H.IsHistory D → ∀ t : ℝ, rb_Hyp D H t → t ≤ D.tf → ∀ i : Fin N, i ∉ D.O →
      t ≤ H.entry D i → ∀ l : ℕ, ∀ U : ℝ, U = 2 ^ l * sc eUm N → U ≤ (N : ℝ) ^ 5 →
      ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t →
      ((Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i) ∧
          U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U)).card : ℝ) ≤
        C * logScale N * (1 + (t₂ - t₁) * U / H.hi D t i) := by
  obtain ⟨K, hK, hP⟩ := rc_piece T pad Cf cf
  refine ⟨K, hK, fun m₀ CR hCR => ?_⟩
  obtain ⟨C, hC, N₀, hN⟩ := hP m₀ CR hCR
  refine ⟨C, hC, max N₀ 2, fun f hf N hNN D hD hpad hm RT H hH t hyp ht i hiO hti l U hUd hU5 t₁ t₂ ht₁ ht₁₂ ht₂ => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hNN
  have hNN' : N₀ ≤ N := le_trans (le_max_left _ _) hNN
  have hN1 : 1 ≤ N := by omega
  have hL0 : 0 ≤ logScale N := by linarith [ro_logScale_ge hN2]
  have hCL : 0 ≤ C * logScale N := mul_nonneg hC.le hL0
  have hUpos : 0 < U := by
    rw [hUd]; exact mul_pos (by positivity) (rs_sc_pos _ N hN1)
  have hpos : 0 < H.hi D t i := lt_of_lt_of_le (rs_sc_pos ehs N hN1) (le_max_left _ _)
  have hcard : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → (b - a) * U ≤ H.hi D t i →
      ((Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc a b, j ∈ H.partners D u i) ∧
          U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U)).card : ℝ) ≤ C * logScale N :=
    fun a b ha hab hb hle => hN f hf N hNN' D hD hpad hm RT H hH t hyp ht i hiO hti l U hUd hU5 a b ha hab hb hle
  have hkey : ∀ k : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → (b - a) * U ≤ ((k : ℝ) + 1) * H.hi D t i →
      ((Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc a b, j ∈ H.partners D u i) ∧
          U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U)).card : ℝ) ≤
        ((k : ℝ) + 1) * (C * logScale N) := by
    intro k
    induction k with
    | zero =>
      intro a b ha hab hb hle
      have := hcard a b ha hab hb (by simpa using hle)
      simpa using this
    | succ k ih =>
      intro a b ha hab hb hle
      have hkpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      by_cases hsm : (b - a) * U ≤ H.hi D t i
      · have := hcard a b ha hab hb hsm
        push_cast
        nlinarith [mul_nonneg hkpos hCL]
      · push_neg at hsm
        obtain ⟨m, hm⟩ : ∃ m : ℝ, m = b - H.hi D t i / U := ⟨_, rfl⟩
        have hdiv : H.hi D t i / U * U = H.hi D t i := div_mul_cancel₀ _ hUpos.ne'
        have hx0 : 0 ≤ H.hi D t i / U := div_nonneg hpos.le hUpos.le
        have hbm : (b - m) * U = H.hi D t i := by rw [hm, sub_sub_cancel, hdiv]
        have hmaU : (m - a) * U = (b - a) * U - H.hi D t i := by
          rw [hm]; linear_combination -hdiv
        have hma : a ≤ m := by
          by_contra hc
          push_neg at hc
          have : (m - a) * U < 0 := mul_neg_of_neg_of_pos (by linarith) hUpos
          linarith
        have hmb : m ≤ b := by linarith
        have hle' : (b - a) * U ≤ ((k : ℝ) + 1 + 1) * H.hi D t i := by push_cast at hle; linarith
        have hsplit := rc_split (fun u j => j ∈ H.partners D u i)
          (fun j => U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U) a m b hma hmb
        have hsplit' := (Nat.cast_le (α := ℝ)).2 hsplit
        push_cast at hsplit'
        have h1 := ih a m ha hma (le_trans hmb hb) (by linarith)
        have h2 := hcard m b (le_trans ha hma) hmb hb hbm.le
        push_cast
        linarith
  have hx0 : 0 ≤ (t₂ - t₁) * U / H.hi D t i := div_nonneg (mul_nonneg (by linarith) hUpos.le) hpos.le
  have hfl := hkey ⌊(t₂ - t₁) * U / H.hi D t i⌋₊ t₁ t₂ ht₁ ht₁₂ ht₂ (by
    have h := (div_lt_iff₀ hpos).1 (Nat.lt_floor_add_one ((t₂ - t₁) * U / H.hi D t i))
    linarith)
  have hkx : ((⌊(t₂ - t₁) * U / H.hi D t i⌋₊ : ℕ) : ℝ) ≤ (t₂ - t₁) * U / H.hi D t i :=
    Nat.floor_le hx0
  have hmul := mul_le_mul_of_nonneg_right hkx hCL
  linarith

end ChaosF.Proofs
