module

public import RieszChaos.ProofsB.SignCore.SgwBasic

/-! # SGW G3. Products of weights of sets which meet. -/

@[expose] public section
namespace RieszChaos.ProofsB

theorem sgw_prod_union_le {V : Type} [Fintype V] [DecidableEq V] {ω : Sym2 V → ℝ}
    (h0 : ∀ e, 0 ≤ ω e) (h1 : ∀ e, ω e ≤ 1) (G₁ G₂ : Finset (Sym2 V)) :
    (∏ e ∈ G₁, ω e) * (∏ e ∈ G₂, ω e) ≤ ∏ e ∈ G₁ ∪ G₂, ω e := by
  rw [← Finset.prod_union_inter]
  have hi : ∏ e ∈ G₁ ∩ G₂, ω e ≤ 1 := Finset.prod_le_one₀ (fun e _ => h0 e) (fun e _ => h1 e)
  have hu : 0 ≤ ∏ e ∈ G₁ ∪ G₂, ω e := Finset.prod_nonneg fun e _ => h0 e
  exact mul_le_of_le_one_right hu hi

/-- G3. Products of weights of sets which meet. -/
theorem sgw_mul (m n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ}, (∀ e, 0 ≤ ω e ∧ ω e ≤ 1) → ∀ A B : Finset V, (A ∩ B).Nonempty →
      sgwAn ω m A * sgwAn ω n B ≤ C * sgwAn ω (m + n) (A ∪ B) := by
  classical
  refine ⟨(4 : ℝ) ^ (m + n), by positivity, fun {V} _ _ {ω} hω A B hAB => ?_⟩
  have h0 : ∀ e, 0 ≤ ω e := fun e => (hω e).1
  have h1 : ∀ e, ω e ≤ 1 := fun e => (hω e).2
  have hC1 : (1 : ℝ) ≤ (4 : ℝ) ^ (m + n) := one_le_pow₀ (by norm_num)
  obtain ⟨x, hx⟩ := hAB
  have hxA : x ∈ A := (Finset.mem_inter.1 hx).1
  have hxB : x ∈ B := (Finset.mem_inter.1 hx).2
  by_cases hA : A.card ≤ 1
  · have hsub : A ⊆ B := fun y hy => by
      rw [Finset.card_le_one.1 hA y hy x hxA]; exact hxB
    rw [Finset.union_eq_right.2 hsub, sgwAn_small hA, one_mul]
    have := sgwAn_mono_edges h0 (Nat.le_add_left n m) B
    nlinarith [sgwAn_nonneg h0 (m + n) B]
  by_cases hB : B.card ≤ 1
  · have hsub : B ⊆ A := fun y hy => by
      rw [Finset.card_le_one.1 hB y hy x hxB]; exact hxA
    rw [Finset.union_eq_left.2 hsub, sgwAn_small hB, mul_one]
    have := sgwAn_mono_edges h0 (Nat.le_add_right m n) A
    nlinarith [sgwAn_nonneg h0 (m + n) A]
  have hAU : A ⊆ A ∪ B := Finset.subset_union_left
  have hUc : 2 ≤ (A ∪ B).card := le_trans (by omega) (Finset.card_le_card hAU)
  have hpair : ∀ G₁ G₂ : Finset (Sym2 V),
      (if G₁.card ≤ m ∧ SgwConn G₁ ∧ A ⊆ sgwVerts G₁ then ∏ e ∈ G₁, ω e else 0) *
      (if G₂.card ≤ n ∧ SgwConn G₂ ∧ B ⊆ sgwVerts G₂ then ∏ e ∈ G₂, ω e else 0) ≤
      (if (G₁ ∪ G₂).card ≤ m + n ∧ SgwConn (G₁ ∪ G₂) ∧ A ∪ B ⊆ sgwVerts (G₁ ∪ G₂) then
        ∏ e ∈ G₁ ∪ G₂, ω e else 0) := by
    intro G₁ G₂
    by_cases c1 : G₁.card ≤ m ∧ SgwConn G₁ ∧ A ⊆ sgwVerts G₁
    · by_cases c2 : G₂.card ≤ n ∧ SgwConn G₂ ∧ B ⊆ sgwVerts G₂
      · have hc1 := c1.1
        have hc2 := c2.1
        have hcard : (G₁ ∪ G₂).card ≤ m + n :=
          le_trans (Finset.card_union_le G₁ G₂) (by omega)
        have hconn : SgwConn (G₁ ∪ G₂) :=
          sgw_conn_union c1.2.1 c2.2.1 (c1.2.2 hxA) (c2.2.2 hxB)
        have hcov : A ∪ B ⊆ sgwVerts (G₁ ∪ G₂) :=
          Finset.union_subset (c1.2.2.trans (sgwVerts_mono Finset.subset_union_left))
            (c2.2.2.trans (sgwVerts_mono Finset.subset_union_right))
        have hcond : (G₁ ∪ G₂).card ≤ m + n ∧ SgwConn (G₁ ∪ G₂) ∧
            A ∪ B ⊆ sgwVerts (G₁ ∪ G₂) := ⟨hcard, hconn, hcov⟩
        rw [if_pos c1, if_pos c2, if_pos hcond]
        exact sgw_prod_union_le h0 h1 G₁ G₂
      · rw [if_neg c2, mul_zero]
        split_ifs
        · exact Finset.prod_nonneg fun e _ => h0 e
        · exact le_refl _
    · rw [if_neg c1, zero_mul]
      split_ifs
      · exact Finset.prod_nonneg fun e _ => h0 e
      · exact le_refl _
  have hsum : ∑ p ∈ (Finset.univ : Finset (Finset (Sym2 V) × Finset (Sym2 V))),
      (if (p.1 ∪ p.2).card ≤ m + n ∧ SgwConn (p.1 ∪ p.2) ∧ A ∪ B ⊆ sgwVerts (p.1 ∪ p.2) then
        ∏ e ∈ p.1 ∪ p.2, ω e else 0) ≤
      ∑ G ∈ (Finset.univ : Finset (Finset (Sym2 V))),
        ((2 ^ G.card * 2 ^ G.card : ℕ) : ℝ) *
          (if G.card ≤ m + n ∧ SgwConn G ∧ A ∪ B ⊆ sgwVerts G then ∏ e ∈ G, ω e else 0) := by
    refine sgw_fibre (Finset.univ : Finset (Finset (Sym2 V) × Finset (Sym2 V)))
      (Finset.univ : Finset (Finset (Sym2 V))) (fun p => p.1 ∪ p.2) (fun _ _ => Finset.mem_univ _)
      (fun G => 2 ^ G.card * 2 ^ G.card) ?_ (fun G =>
        if G.card ≤ m + n ∧ SgwConn G ∧ A ∪ B ⊆ sgwVerts G then ∏ e ∈ G, ω e else 0) ?_
    · intro y _
      calc (Finset.filter (fun p : Finset (Sym2 V) × Finset (Sym2 V) => p.1 ∪ p.2 = y)
              Finset.univ).card
          ≤ (y.powerset ×ˢ y.powerset).card := by
            apply Finset.card_le_card
            intro p hp
            rw [Finset.mem_filter] at hp
            rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
            exact ⟨hp.2 ▸ Finset.subset_union_left, hp.2 ▸ Finset.subset_union_right⟩
        _ = 2 ^ y.card * 2 ^ y.card := by rw [Finset.card_product, Finset.card_powerset]
    · intro G
      split_ifs
      · exact Finset.prod_nonneg fun e _ => h0 e
      · exact le_refl _
  have hKb : ∀ G : Finset (Sym2 V),
      ((2 ^ G.card * 2 ^ G.card : ℕ) : ℝ) *
          (if G.card ≤ m + n ∧ SgwConn G ∧ A ∪ B ⊆ sgwVerts G then ∏ e ∈ G, ω e else 0) ≤
      (4 : ℝ) ^ (m + n) *
          (if G.card ≤ m + n ∧ SgwConn G ∧ A ∪ B ⊆ sgwVerts G then ∏ e ∈ G, ω e else 0) := by
    intro G
    split_ifs with hc
    · apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun e _ => h0 e)
      have h4 : ((2 ^ G.card * 2 ^ G.card : ℕ) : ℝ) = (4 : ℝ) ^ G.card := by
        rw [← mul_pow]; norm_num
      rw [h4]
      exact pow_le_pow_right₀ (by norm_num) hc.1
    · simp
  have hsumω := Fintype.sum_prod_type (fun p : Finset (Sym2 V) × Finset (Sym2 V) =>
      (if (p.1 ∪ p.2).card ≤ m + n ∧ SgwConn (p.1 ∪ p.2) ∧ A ∪ B ⊆ sgwVerts (p.1 ∪ p.2) then
        ∏ e ∈ p.1 ∪ p.2, ω e else 0))
  rw [sgwAn_big (by omega : 2 ≤ A.card), sgwAn_big (by omega : 2 ≤ B.card),
    sgwAn_big hUc, Finset.sum_mul_sum]
  calc _ ≤ ∑ G₁ : Finset (Sym2 V), ∑ G₂ : Finset (Sym2 V),
      (if (G₁ ∪ G₂).card ≤ m + n ∧ SgwConn (G₁ ∪ G₂) ∧ A ∪ B ⊆ sgwVerts (G₁ ∪ G₂) then
        ∏ e ∈ G₁ ∪ G₂, ω e else 0) :=
        Finset.sum_le_sum fun G₁ _ => Finset.sum_le_sum fun G₂ _ => hpair G₁ G₂
    _ = ∑ p : Finset (Sym2 V) × Finset (Sym2 V),
      (if (p.1 ∪ p.2).card ≤ m + n ∧ SgwConn (p.1 ∪ p.2) ∧ A ∪ B ⊆ sgwVerts (p.1 ∪ p.2) then
        ∏ e ∈ p.1 ∪ p.2, ω e else 0) := hsumω.symm
    _ ≤ _ := le_trans (by simpa [Finset.mem_univ] using hsum) (Finset.sum_le_sum fun G _ => hKb G)
    _ = (4 : ℝ) ^ (m + n) * ∑ G ∈ (Finset.univ : Finset (Finset (Sym2 V))),
        (if G.card ≤ m + n ∧ SgwConn G ∧ A ∪ B ⊆ sgwVerts G then ∏ e ∈ G, ω e else 0) := by
        rw [Finset.mul_sum]
    _ = _ := by rw [← sgwAn_big hUc]

end RieszChaos.ProofsB
