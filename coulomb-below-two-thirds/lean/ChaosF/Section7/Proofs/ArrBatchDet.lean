module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Max

/-! Erase the support of a maximal admissible family of disjoint batches. -/

@[expose] public section

namespace ChaosF.Proofs

open Finset

private lemma arr_batch_append {α : Type} {N d k t : ℕ} (G A : Finset α)
    (Q : α → (Fin d → Fin N) → Prop) {x : α} (hx : x ∈ G) (hA : A ⊆ G)
    (hcard : A.card ≤ t) (M : Fin (t * k) → Fin d → Fin N) (K : Fin k → Fin d → Fin N)
    (hM : Function.Injective (Function.uncurry M)) (hK : Function.Injective (Function.uncurry K))
    (hMQ : ∀ e, ∃ y ∈ A, Q y (M e)) (hKQ : ∀ e, Q x (K e))
    (hdis : ∀ e f i j, M e i ≠ K f j) :
    ∃ B : Finset α, B ⊆ G ∧ B.card ≤ t + 1 ∧
      ∃ L : Fin ((t + 1) * k) → Fin d → Fin N,
        Function.Injective (Function.uncurry L) ∧ ∀ e, ∃ y ∈ B, Q y (L e) := by
  classical
  let e : Fin ((t + 1) * k) ≃ Fin (t * k) ⊕ Fin k :=
    (Fin.castOrderIso (Nat.succ_mul t k)).toEquiv.trans finSumFinEquiv.symm
  let W := Sum.elim M K
  have hW : Function.Injective (Function.uncurry W) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have h : (a, i) = (b, j) := hM hab
        exact congrArg (fun p : Fin (t * k) × Fin d => (Sum.inl p.1, p.2)) h
      | inr b => exact (hdis a b i j hab).elim
    | inr a =>
      cases b with
      | inl b => exact (hdis b a j i hab.symm).elim
      | inr b =>
        have h : (a, i) = (b, j) := hK hab
        exact congrArg (fun p : Fin k × Fin d => (Sum.inr p.1, p.2)) h
  refine ⟨insert x A, insert_subset hx hA, (card_insert_le _ _).trans (Nat.add_le_add_right hcard 1),
    W ∘ e, ?_, ?_⟩
  · intro a b hab
    exact (e.prodCongr (Equiv.refl (Fin d))).injective (hW hab)
  · intro j
    rcases he : e j with f | f
    · obtain ⟨y, hy, hf⟩ := hMQ f
      exact ⟨y, mem_insert_of_mem hy, by simpa only [Function.comp_apply, W, he, Sum.elim_inl] using hf⟩
    · exact ⟨x, mem_insert_self _ _, by simpa only [Function.comp_apply, W, he, Sum.elim_inr] using hKQ f⟩

theorem arr_batch_det {α : Type} {N d : ℕ} (G : Finset α)
    (Q : α → (Fin d → Fin N) → Prop) (k m : ℕ) (hm : 1 ≤ m)
    (h : ¬ ∃ A : Finset α, A ⊆ G ∧ A.card ≤ m ∧
      ∃ M : Fin (m * k) → Fin d → Fin N, Function.Injective (Function.uncurry M) ∧
        ∀ e, ∃ x ∈ A, Q x (M e)) :
    ∃ D : Finset (Fin N), D.card ≤ d * ((m - 1) * k) ∧
      ∀ x ∈ G, ¬ ∃ M : Fin k → Fin d → Fin N,
        Function.Injective (Function.uncurry M) ∧ ∀ e, Q x (M e) ∧ ∀ i, M e i ∉ D := by
  classical
  let W (t : ℕ) : Prop := ∃ A : Finset α, A ⊆ G ∧ A.card ≤ t ∧
    ∃ M : Fin (t * k) → Fin d → Fin N, Function.Injective (Function.uncurry M) ∧
      ∀ e, ∃ x ∈ A, Q x (M e)
  let T := (range (m + 1)).filter W
  have hzero : W 0 := by
    unfold W
    rw [Nat.zero_mul]
    refine ⟨∅, empty_subset _, by simp, Fin.elim0, ?_, fun e => Fin.elim0 e⟩
    intro a
    exact Fin.elim0 a.1
  have hT : T.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), hzero⟩⟩
  obtain ⟨t, ht, hmax⟩ := exists_max_image T id hT
  obtain ⟨htm, hw⟩ := mem_filter.mp ht
  have htm' : t < m := by
    have hle := mem_range.mp htm
    by_contra! hge
    have he : t = m := by omega
    exact h (he ▸ hw)
  obtain ⟨A, hA, hAcard, M, hM, hMQ⟩ := hw
  let D := univ.image (Function.uncurry M)
  have hD : D.card ≤ d * ((m - 1) * k) := by
    calc
      _ ≤ (univ : Finset (Fin (t * k) × Fin d)).card := card_image_le
      _ = d * (t * k) := by simp [Fintype.card_prod, Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left d (Nat.mul_le_mul_right k (by omega))
  refine ⟨D, hD, ?_⟩
  intro x hx hnew
  obtain ⟨K, hK, hKQ⟩ := hnew
  have hdis (a : Fin (t * k)) (b : Fin k) (i j : Fin d) : M a i ≠ K b j := by
    intro he
    apply (hKQ b).2 j
    exact mem_image.mpr ⟨(a, i), mem_univ _, he⟩
  have hnext : W (t + 1) :=
    arr_batch_append G A Q hx hA hAcard M K hM hK hMQ (fun e => (hKQ e).1) hdis
  have htn : t + 1 ∈ T := mem_filter.mpr ⟨mem_range.mpr (by omega), hnext⟩
  have hle := hmax _ htn
  change t + 1 ≤ t at hle
  omega

end ChaosF.Proofs
