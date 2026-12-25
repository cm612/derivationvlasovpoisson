module

public import ChaosF.Section3.Proofs.GroupOmit

/-! # Part F, Section 4: disjoint tuples of finitely many types (`S:prices`, P2)

Outside a set of small probability, every batch of `b` pairwise disjoint injective tuples of the
events `E σ n` meets a label set `O` of fewer than `b m₀` labels (`group_omit_proof` with `r = 1`).
Applying the same statement to the tuples avoiding `O` (no batch of size `b` among them) and taking a
maximal disjoint family of them gives a second set `O'`, and `O ∪ O'` meets every tuple of the
events. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset

/-- **Disjoint tuples** (P2). -/
theorem prc_disjoint {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Ty : Type*} [Fintype Ty] {N m₀ : ℕ} (hm₀ : 1 ≤ m₀) (E : Ty → (n : ℕ) → Set (Fin (n + 1) → α))
    (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ σ : Ty, ∑ n ∈ Finset.range m₀,
      (N : ℝ) ^ (n + 1) * (Measure.pi (fun _ : Fin (n + 1) => μ) (E σ n)).toReal ≤ M)
    (b : ℕ) (hb : 1 ≤ b) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => μ) Gᶜ ≤
        ENNReal.ofReal ((Fintype.card Ty : ℝ) * (Real.exp 1 * M / b) ^ b) ∧
      ∀ Z ∈ G, ∀ σ : Ty, ∃ O : Finset (Fin N), O.card < 2 * b * m₀ ∧
        ∀ n < m₀, ∀ x : Fin (n + 1) → Fin N, Function.Injective x →
          (fun j => Z (x j)) ∈ E σ n → ∃ j, x j ∈ O := by
  classical
  obtain ⟨G, hGm, hGb, hGO⟩ := group_omit_proof μ hm₀ E M hM0 hM b 1 hb le_rfl
  refine ⟨G, hGm, by simpa using hGb, ?_⟩
  intro Z hZ σ
  obtain ⟨O, hOc, hOb⟩ := hGO Z hZ
  have hOc' : O.card < b * m₀ := by simpa using hOc
  -- the families of disjoint tuples of type `σ` avoiding `O`
  let Fam : Finset (Finset (GoTup N m₀)) := (Finset.univ : Finset (Finset (GoTup N m₀))).filter
    fun B => (∀ x ∈ B, Function.Injective x.2 ∧ (fun j => Z (x.2 j)) ∈ E σ x.1.val ∧
        Disjoint (goSupp x) O) ∧ (B : Set (GoTup N m₀)).PairwiseDisjoint goSupp
  have hne : (∅ : Finset (GoTup N m₀)) ∈ Fam := by
    simp [Fam]
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image Fam Finset.card ⟨∅, hne⟩
  have hB₀' := hB₀
  simp only [Fam, Finset.mem_filter, Finset.mem_univ, true_and] at hB₀'
  -- no family of `b` such tuples
  have hsmall : B₀.card < b := by
    by_contra hge
    obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq (not_lt.1 hge)
    have hbatch : GoBatch E b Z σ B' := by
      refine ⟨hB'card, fun x hx => ⟨(hB₀'.1 x (hB'sub hx)).1, (hB₀'.1 x (hB'sub hx)).2.1⟩, ?_⟩
      exact fun x hx y hy hxy => hB₀'.2 (hB'sub hx) (hB'sub hy) hxy
    obtain ⟨x, hx, j, hj⟩ := hOb σ B' hbatch
    exact Finset.disjoint_left.1 (hB₀'.1 x (hB'sub hx)).2.2
      (show x.2 j ∈ goSupp x from Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩) hj
  -- the labels of the maximal family
  have hO'card : (B₀.biUnion goSupp).card ≤ B₀.card * m₀ := by
    refine (card_biUnion_le).trans ?_
    calc ∑ x ∈ B₀, (goSupp x).card ≤ ∑ _x ∈ B₀, m₀ := sum_le_sum fun x _ => go_supp_card x
      _ = B₀.card * m₀ := by simp [sum_const]
  refine ⟨O ∪ B₀.biUnion goSupp, ?_, ?_⟩
  · have h1 := card_union_le O (B₀.biUnion goSupp)
    have h2 : B₀.card * m₀ < b * m₀ := by
      have := hsmall
      nlinarith
    calc (O ∪ B₀.biUnion goSupp).card ≤ O.card + (B₀.biUnion goSupp).card := h1
      _ < b * m₀ + b * m₀ := by omega
      _ = 2 * b * m₀ := by ring
  · intro n hn x hx hxE
    by_cases hA : ∃ j, x j ∈ O
    · obtain ⟨j, hj⟩ := hA
      exact ⟨j, Finset.mem_union_left _ hj⟩
    have hAx : ∀ j, x j ∉ O := fun j hj => hA ⟨j, hj⟩
    let y : GoTup N m₀ := ⟨⟨n, hn⟩, x⟩
    have hy : Function.Injective y.2 ∧ (fun j => Z (y.2 j)) ∈ E σ y.1.val ∧ Disjoint (goSupp y) O := by
      refine ⟨hx, hxE, Finset.disjoint_left.2 ?_⟩
      intro a ha haO
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (show a ∈ Finset.univ.image x from ha)
      exact hAx j haO
    have hmeet : ∃ j, x j ∈ B₀.biUnion goSupp := by
      by_cases hyB : y ∈ B₀
      · exact ⟨0, Finset.mem_biUnion.2 ⟨y, hyB, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩⟩
      · by_contra hnot
        have hdisj : Disjoint (goSupp y) (B₀.biUnion goSupp) := by
          rw [Finset.disjoint_left]
          intro a ha haO
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (show a ∈ Finset.univ.image x from ha)
          exact hnot ⟨j, haO⟩
        have hins : insert y B₀ ∈ Fam := by
          simp only [Fam, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun z hz => ?_, ?_⟩
          · rcases Finset.mem_insert.1 hz with rfl | hz
            · exact hy
            · exact hB₀'.1 z hz
          · rw [Finset.coe_insert]
            refine hB₀'.2.insert fun j hj _ => ?_
            exact Disjoint.mono_right (fun a ha => Finset.mem_biUnion.2 ⟨j, hj, ha⟩) hdisj
        have hcard : (insert y B₀).card = B₀.card + 1 := card_insert_of_notMem hyB
        have := hmax _ hins
        omega
    obtain ⟨j, hj⟩ := hmeet
    exact ⟨j, Finset.mem_union_right _ hj⟩

end ChaosF.Proofs
