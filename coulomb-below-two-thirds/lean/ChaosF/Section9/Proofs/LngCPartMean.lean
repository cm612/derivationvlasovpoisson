module

public import ChaosF.Section3.Proofs.DpHitSet
public import ChaosF.Section9.LongDefs

/-! Bound the sharp pair mean of a family with a uniform number of tests per slab. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest)
open S9 Classical

private lemma lngC_part_pad {N K m : ℕ} (a B U : ℝ)
    (S : ℕ → Finset (Fin N)) (τ : ℕ → Fin N → VisitTest)
    (hS : ∀ l ∈ Finset.range K, (S l).card ≤ m)
    (hτ : ∀ l ∈ Finset.range K, ∀ j ∈ S l,
      (τ l j).start = (l : ℝ)*a ∧ (τ l j).len = a ∧ (τ l j).B = B ∧ (τ l j).U = U) :
    ∃ F : Fin m → ℕ → VisitTest,
      (∀ (i : Fin m) (l : ℕ), l ∈ Finset.range K →
        (F i l).start = (l : ℝ)*a ∧ (F i l).len = a ∧ (F i l).B = B ∧ (F i l).U = U) ∧
      ∀ l ∈ Finset.range K, ∀ j ∈ S l, ∃ i, F i l = τ l j := by
  let idx (l : ℕ) (hl : l ∈ Finset.range K) : S l ↪ Fin m :=
    (S l).equivFin.toEmbedding.trans (Fin.castLEEmb (hS l hl))
  let F (i : Fin m) (l : ℕ) : VisitTest :=
    if hl : l ∈ Finset.range K then
      if h : ∃ j : S l, idx l hl j = i then τ l (Classical.choose h : S l)
      else ⟨fun _ => 0, (l : ℝ)*a, a, B, U⟩
    else ⟨fun _ => 0, (l : ℝ)*a, a, B, U⟩
  refine ⟨F, ?_, ?_⟩
  · intro i l hl
    dsimp only [F]
    rw [dif_pos hl]
    split_ifs with h
    · exact hτ l hl _ (Classical.choose h).2
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · intro l hl j hj
    refine ⟨idx l hl ⟨j, hj⟩, ?_⟩
    have h : ∃ j' : S l, idx l hl j' = idx l hl ⟨j, hj⟩ := ⟨⟨j, hj⟩, rfl⟩
    dsimp only [F]
    rw [dif_pos hl, dif_pos h, (idx l hl).injective (Classical.choose_spec h)]

theorem lngC_part_mean {N : ℕ} (P : Pm) (D : Block N) (δ a B U : ℝ) (K m : ℕ)
    (S : ℕ → Finset (Fin N)) (τ : ℕ → Fin N → VisitTest)
    (hδ : 0 < δ) (ha : 0 < a) (hU : 0 ≤ U) (hS : ∀ l ∈ Finset.range K, (S l).card ≤ m)
    (hτ : ∀ l ∈ Finset.range K, ∀ j ∈ S l,
      (τ l j).start = (l:ℝ)*a ∧ (τ l j).len = a ∧ (τ l j).B = B ∧ (τ l j).U = U ∧
      LOk P D (τ l j) ∧ B/U ≤ (N:ℝ)^(-P.κ)*δ) :
    ∃ L : Finset VisitTest, (∀ l ∈ Finset.range K, ∀ j ∈ S l, τ l j ∈ L) ∧
      (∀ t ∈ L, LOk P D t ∧ t.B/t.U ≤ (N:ℝ)^(-P.κ)*δ) ∧ L.card ≤ m*K ∧
      ∑ x ∈ L, ∑ y ∈ L, VisitTest.meanSharp δ x y ≤ (m:ℝ)^2*(U^2*B^4)*((K:ℝ)*a)*(4/δ^2) := by
  obtain ⟨F, hF, hpad⟩ := lngC_part_pad a B U S τ hS (fun l hl j hj =>
    let h := hτ l hl j hj
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  let L := (Finset.range K).biUnion (fun l => (S l).image (τ l))
  let L' := ((Finset.univ : Finset (Fin m)) ×ˢ Finset.range K).image (fun p => F p.1 p.2)
  have hL : L ⊆ L' := by
    intro t ht
    obtain ⟨l, hl, hl'⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨i, hi⟩ := hpad l hl j hj
    exact Finset.mem_image.mpr ⟨(i, l), Finset.mem_product.mpr ⟨Finset.mem_univ _, hl⟩, hi⟩
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro l hl j hj
    exact Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image_of_mem _ hj⟩
  · intro t ht
    obtain ⟨l, hl, hl'⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl'
    have h := hτ l hl j hj
    rw [h.2.2.1, h.2.2.2.1]
    exact h.2.2.2.2
  · calc
      L.card ≤ ∑ l ∈ Finset.range K, ((S l).image (τ l)).card := Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ Finset.range K, m :=
        Finset.sum_le_sum fun l hl => Finset.card_image_le.trans (hS l hl)
      _ = _ := by simp [Nat.mul_comm]
  · have hnn (x y : VisitTest) (hx : x ∈ L') (hy : y ∈ L') : 0 ≤ VisitTest.meanSharp δ x y := by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      have hp' := hF p.1 p.2 (Finset.mem_product.mp hp).2
      have hq' := hF q.1 q.2 (Finset.mem_product.mp hq).2
      exact dp_ms_nonneg δ _ _ (hp'.2.1 ▸ ha.le) (hq'.2.1 ▸ ha.le)
        (hp'.2.2.2 ▸ hU) (hq'.2.2.2 ▸ hU)
    have hbound := dp_hs3 δ a B U K (Finset.univ : Finset (Fin m)) F hδ ha hU
      (fun i _ l hl => hF i l hl)
    calc
      _ ≤ ∑ x ∈ L, ∑ y ∈ L', VisitTest.meanSharp δ x y :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum_of_subset_of_nonneg hL
          (fun y hy _ => hnn x y (hL hx) hy)
      _ ≤ ∑ x ∈ L', ∑ y ∈ L', VisitTest.meanSharp δ x y :=
        Finset.sum_le_sum_of_subset_of_nonneg hL (fun x hx _ =>
          Finset.sum_nonneg fun y hy => hnn x y hx hy)
      _ ≤ _ := by simpa only [Finset.card_univ, Fintype.card_fin] using hbound

end ChaosF.Proofs
