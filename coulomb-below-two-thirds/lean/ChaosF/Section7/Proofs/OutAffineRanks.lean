module

public import ChaosF.Section7.Proofs.OutAffineLabelVariation
public import ChaosF.Section7.Proofs.OutAffineVariation

/-! # Rank coordinates as differences of maximal sums -/

@[expose] public section

namespace ChaosF.Proofs

open Set

private lemma out_rank_threshold {n : ℕ} (p : Fin n → ℝ) (c : ℝ)
    (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (hin : ∀ i ∈ A, c ≤ p i) (hout : ∀ i ∉ A, p i ≤ c) :
    ∑ i ∈ B, p i ≤ ∑ i ∈ A, p i := by
  classical
  have hBA : B \ (A ∩ B) = B \ A := by ext i; simp
  have hAB : A \ (A ∩ B) = A \ B := by ext i; simp
  have hB := Finset.sum_sdiff (f := p) (Finset.inter_subset_right : A ∩ B ⊆ B)
  have hA := Finset.sum_sdiff (f := p) (Finset.inter_subset_left : A ∩ B ⊆ A)
  rw [hBA] at hB
  rw [hAB] at hA
  have hdiff : ∑ i ∈ B \ A, p i ≤ ∑ i ∈ A \ B, p i := by
    calc
      _ ≤ ∑ _i ∈ B \ A, c := Finset.sum_le_sum fun i hi => hout i (Finset.mem_sdiff.mp hi).2
      _ = ∑ _i ∈ A \ B, c := by rw [Finset.sum_const, Finset.sum_const, Finset.card_sdiff_comm hcard]
      _ ≤ _ := Finset.sum_le_sum fun i hi => hin i (Finset.mem_sdiff.mp hi).1
  rw [← hA, ← hB]
  exact add_le_add hdiff le_rfl

/-- Every labelled entry appears as the difference between two successive maximal sums. -/
theorem out_affine_ranks {n : ℕ} (p : Fin n → ℝ) (s : ℕ → ℝ)
    (hs : ∀ k ≤ n, ∃ A : Finset (Fin n), A.card = k ∧ s k = ∑ i ∈ A, p i ∧
      ∀ B : Finset (Fin n), B.card = k → ∑ i ∈ B, p i ≤ s k)
    (i : Fin n) : ∃ k : Fin n, p i = s (k.val + 1) - s k.val := by
  classical
  let A := (Finset.univ : Finset (Fin n)).filter (fun j => p i < p j)
  let B := insert i A
  have hnot : i ∉ A := by simp [A]
  have hcard : B.card = A.card + 1 := Finset.card_insert_of_notMem hnot
  have hBn : B.card ≤ n := by simpa using Finset.card_le_univ B
  have hAn : A.card < n := by omega
  have hAin (j : Fin n) (hj : j ∈ A) : p i ≤ p j :=
    (Finset.mem_filter.mp hj).2.le
  have hAout (j : Fin n) (hj : j ∉ A) : p j ≤ p i :=
    le_of_not_gt fun hj' => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)
  have hBin (j : Fin n) (hj : j ∈ B) : p i ≤ p j := by
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact le_rfl
    · exact hAin j hj'
  have hBout (j : Fin n) (hj : j ∉ B) : p j ≤ p i :=
    hAout j fun hj' => hj (Finset.mem_insert_of_mem hj')
  have hsum (C : Finset (Fin n)) (hCn : C.card ≤ n)
      (hCin : ∀ j ∈ C, p i ≤ p j) (hCout : ∀ j ∉ C, p j ≤ p i) :
      s C.card = ∑ j ∈ C, p j := by
    obtain ⟨W, hW, he, hmax⟩ := hs C.card hCn
    exact le_antisymm (he ▸ out_rank_threshold p (p i) C W hW.symm hCin hCout) (hmax C rfl)
  refine ⟨⟨A.card, hAn⟩, ?_⟩
  change p i = s (A.card + 1) - s A.card
  rw [← hcard, hsum B hBn hBin hBout, hsum A hAn.le hAin hAout]
  dsimp only [B]
  rw [Finset.sum_insert hnot, add_sub_cancel_right]

/-- A continuous selection of rank differences has controlled variation whenever
the maximal sums are convex and uniformly bounded. -/
theorem out_affine_rank_variation {n : ℕ} (x : ℝ → ℝ) (s : ℕ → ℝ → ℝ)
    {a b R : ℝ} (hR : 0 ≤ R) (hx : ContinuousOn x (Icc a b))
    (hp : ∀ u ∈ Icc a b, ∃ j : Fin n, x u = s (j.val + 1) u - s j.val u)
    (hs : ∀ k ≤ n, ConvexOn ℝ (Icc a b) (s k))
    (hRk : ∀ k ≤ n, ∀ u ∈ Icc a b, |s k u| ≤ R)
    (m : ℕ) (t : ℕ → ℝ) (htm : ∀ j ≤ m, t j ∈ Icc a b) (ht : Monotone t) :
    ∑ j ∈ Finset.range m, |x (t (j + 1)) - x (t j)| ≤ 2 * n * (8 * R) := by
  apply out_affine_label_variation x (fun j u => s (j.val + 1) u - s j.val u)
    (show 0 ≤ 8 * R by positivity) hx hp _ m t htm ht
  intro i m' t' h' ht'
  have hu := Nat.succ_le_of_lt i.isLt
  have hd := i.isLt.le
  have hhi := out_affine_variation hR (s (i.val + 1)) (hs _ hu) (hRk _ hu) m' t' h' ht'
  have hlo := out_affine_variation hR (s i.val) (hs _ hd) (hRk _ hd) m' t' h' ht'
  calc
    _ ≤ ∑ j ∈ Finset.range m', (|s (i.val + 1) (t' (j + 1)) - s (i.val + 1) (t' j)| +
        |s i.val (t' (j + 1)) - s i.val (t' j)|) := by
      apply Finset.sum_le_sum
      intro j _
      rw [show (s (i.val + 1) (t' (j + 1)) - s i.val (t' (j + 1))) -
          (s (i.val + 1) (t' j) - s i.val (t' j)) =
          (s (i.val + 1) (t' (j + 1)) - s (i.val + 1) (t' j)) -
          (s i.val (t' (j + 1)) - s i.val (t' j)) by ring]
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (s (i.val + 1) (t' (j + 1)) - s (i.val + 1) (t' j)) 0
          (s i.val (t' (j + 1)) - s i.val (t' j)))
    _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith

end ChaosF.Proofs
