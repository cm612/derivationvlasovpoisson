module

public import RieszChaos.ProofsB.SignCore.Sgw6
public import RieszChaos.ProofsB.SignCore.Sgw5

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

/-- The weights `sgwAn` are nonnegative. -/
theorem sgw7_an_nonneg {V : Type*} [Fintype V] {ω : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ ω e)
    (m : ℕ) (A : Finset V) : 0 ≤ sgwAn ω m A := by
  unfold sgwAn
  split_ifs with h
  · exact zero_le_one
  · exact Finset.sum_nonneg fun G _ => by
      split_ifs with h2
      · exact Finset.prod_nonneg fun e _ => h0 e
      · exact le_rfl

theorem sgw7_block_nonneg {ι L : Type*} [Fintype ι] [Fintype L] {ω : Sym2 (ι ⊕ L) → ℝ}
    (h0 : ∀ e, 0 ≤ ω e) (m : ℕ) (E : Finset ι) : 0 ≤ sgwBlock ω m E :=
  sgw7_an_nonneg h0 m _

/-- A block of one element has weight `1`. -/
theorem sgw7_block_sing {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L]
    (ω : Sym2 (ι ⊕ L) → ℝ) (m : ℕ) (E : Finset ι) (hE : E.card = 1) :
    sgwBlock ω m E = 1 := by
  unfold sgwBlock sgwAn
  rw [ite_eq_left_iff.mpr fun h => absurd (by simp [hE]) h]

/-- The generated weights are nonnegative. -/
theorem sgw7_hull_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {w₀ : Finset ι → ℝ}
    (h0 : ∀ F, 0 ≤ w₀ F) (E : Finset ι) : 0 ≤ sgqHull w₀ E := by
  unfold sgqHull
  split_ifs with h
  · exact zero_le_one
  · exact Finset.sum_nonneg fun 𝓕 _ => by
      split_ifs with h2
      · exact Finset.prod_nonneg fun F _ => h0 F
      · exact le_rfl

open scoped Classical in
/-- G7. The price of the accounting is a sum over partitions and forests. -/
theorem sgw_price (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) : ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {L : Type} [Fintype L] {ω : Sym2 (ι ⊕ L) → ℝ}, (∀ e, 0 ≤ ω e ∧ ω e ≤ 1) →
      ∀ β : ℝ, 0 ≤ β → sgqPrice (sgqHull (sgwBlock ω m)) β ≤
        C * ∑ Q : Finpartition (Finset.univ : Finset ι),
          β ^ (Q.parts.filter fun E => E.card = 1).card *
            ∑ T : Finset (Sym2 (ι ⊕ L)), if SgwForest Q K T then ∏ e ∈ T, ω e else 0 := by
  obtain ⟨K5, C5, hC5, hH⟩ := sgw_hull ι m
  obtain ⟨K6, C6, hC6, hF⟩ := sgw_forest ι K5
  refine ⟨K6, (max 1 C5) ^ Fintype.card ι * C6,
    mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) hC6, ?_⟩
  intro L _ ω hω β hβ
  have h0 : ∀ e, 0 ≤ ω e := fun e => (hω e).1
  have hD : 1 ≤ max 1 C5 := le_max_left _ _
  have hD0 : 0 ≤ max 1 C5 := le_trans zero_le_one hD
  have hhull : ∀ E : Finset ι, 0 ≤ sgqHull (sgwBlock ω m) E ∧
      sgqHull (sgwBlock ω m) E ≤ max 1 C5 * sgwBlock ω K5 E := fun E =>
    ⟨sgw7_hull_nonneg (fun F => sgw7_block_nonneg h0 m F) E,
     (hH (L := L) (ω := ω) hω E).trans
       (mul_le_mul_of_nonneg_right (le_max_right _ _) (sgw7_block_nonneg h0 K5 E))⟩
  have hQ : ∀ Q : Finpartition (Finset.univ : Finset ι),
      ∏ E ∈ Q.parts, (if E.card = 1 then β else sgqHull (sgwBlock ω m) E)
        ≤ (max 1 C5) ^ Fintype.card ι * C6 * (β ^ (Q.parts.filter fun E => E.card = 1).card *
          ∑ T : Finset (Sym2 (ι ⊕ L)), if SgwForest Q K6 T then ∏ e ∈ T, ω e else 0) := by
    intro Q
    have hsplit : ∏ E ∈ Q.parts, (if E.card = 1 then β else sgqHull (sgwBlock ω m) E)
        = β ^ (Q.parts.filter fun E => E.card = 1).card *
          ∏ E ∈ Q.parts.filter fun E => ¬ E.card = 1, sgqHull (sgwBlock ω m) E := by
      rw [Finset.prod_ite, Finset.prod_const]
    have hbound1 : ∏ E ∈ Q.parts.filter fun E => ¬ E.card = 1, sgqHull (sgwBlock ω m) E
        ≤ ∏ E ∈ Q.parts.filter fun E => ¬ E.card = 1, (max 1 C5 * sgwBlock ω K5 E) :=
      Finset.prod_le_prod₀ (fun E _ => (hhull E).1) (fun E _ => (hhull E).2)
    have hbound2 : ∏ E ∈ Q.parts.filter fun E => ¬ E.card = 1, (max 1 C5 * sgwBlock ω K5 E)
        = (max 1 C5) ^ (Q.parts.filter fun E => ¬ E.card = 1).card *
          ∏ E ∈ Q.parts.filter fun E => ¬ E.card = 1, sgwBlock ω K5 E := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have hsing : ∏ E ∈ Q.parts.filter fun E => E.card = 1, sgwBlock ω K5 E = 1 := by
      apply Finset.prod_eq_one
      intro E hE
      exact sgw7_block_sing ω K5 E (Finset.mem_filter.mp hE).2
    have hall : ∏ E ∈ Q.parts, sgwBlock ω K5 E
        = ∏ E ∈ Q.parts.filter fun E => ¬ E.card = 1, sgwBlock ω K5 E := by
      rw [← Finset.prod_filter_mul_prod_filter_not Q.parts (fun E => E.card = 1), hsing, one_mul]
    have hF' : ∏ E ∈ Q.parts, sgwBlock ω K5 E
        ≤ C6 * ∑ T : Finset (Sym2 (ι ⊕ L)), if SgwForest Q K6 T then ∏ e ∈ T, ω e else 0 :=
      hF (L := L) (ω := ω) hω Q
    have hX : ∏ E ∈ Q.parts.filter fun E => ¬ E.card = 1, sgwBlock ω K5 E
        ≤ C6 * ∑ T : Finset (Sym2 (ι ⊕ L)), if SgwForest Q K6 T then ∏ e ∈ T, ω e else 0 := by
      rw [← hall]
      exact hF'
    have hX0 : 0 ≤ ∏ E ∈ Q.parts.filter fun E => ¬ E.card = 1, sgwBlock ω K5 E :=
      Finset.prod_nonneg fun E _ => sgw7_block_nonneg h0 K5 E
    have hcard : (Q.parts.filter fun E => ¬ E.card = 1).card ≤ Fintype.card ι := by
      calc (Q.parts.filter fun E => ¬ E.card = 1).card ≤ Q.parts.card :=
            Finset.card_filter_le _ _
        _ ≤ (Finset.univ : Finset ι).card := Finpartition.card_parts_le_card Q
        _ = Fintype.card ι := Finset.card_univ
    have hpow : (max 1 C5) ^ (Q.parts.filter fun E => ¬ E.card = 1).card
        ≤ (max 1 C5) ^ Fintype.card ι := pow_le_pow_right₀ hD hcard
    have hmid : ∏ E ∈ Q.parts.filter fun E => ¬ E.card = 1, sgqHull (sgwBlock ω m) E
        ≤ (max 1 C5) ^ Fintype.card ι *
          (C6 * ∑ T : Finset (Sym2 (ι ⊕ L)), if SgwForest Q K6 T then ∏ e ∈ T, ω e else 0) :=
      (hbound1.trans hbound2.le).trans (mul_le_mul hpow hX hX0 (pow_nonneg hD0 _))
    rw [hsplit]
    calc β ^ (Q.parts.filter fun E => E.card = 1).card *
          ∏ E ∈ Q.parts.filter fun E => ¬ E.card = 1, sgqHull (sgwBlock ω m) E
        ≤ β ^ (Q.parts.filter fun E => E.card = 1).card *
          ((max 1 C5) ^ Fintype.card ι *
            (C6 * ∑ T : Finset (Sym2 (ι ⊕ L)), if SgwForest Q K6 T then ∏ e ∈ T, ω e else 0)) :=
          mul_le_mul_of_nonneg_left hmid (pow_nonneg hβ _)
      _ = (max 1 C5) ^ Fintype.card ι * C6 * (β ^ (Q.parts.filter fun E => E.card = 1).card *
          ∑ T : Finset (Sym2 (ι ⊕ L)), if SgwForest Q K6 T then ∏ e ∈ T, ω e else 0) := by ring
  unfold sgqPrice
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun Q _ => hQ Q

end RieszChaos.ProofsB
