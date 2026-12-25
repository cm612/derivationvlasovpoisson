module
public import ChaosF.Section4.Proofs.TrpBounds

/-! # `trp_pass_stmt`: deterministic pair-sum lemmas (helper prefix `trp_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- A sum over `G` of the indicator of the complement of `S`. -/
theorem trp_sum_ite_le {ι : Type*} [DecidableEq ι] [Fintype ι] (G S : Finset ι) {R : ℝ} (hR : 0 ≤ R) :
    ∑ j ∈ G, (if j ∈ S then (0:ℝ) else R) ≤ (Sᶜ.card : ℝ) * R := by
  have h1 : ∑ j ∈ G, (if j ∈ S then (0:ℝ) else R) = ∑ j ∈ G, (if j ∈ Sᶜ then R else 0) :=
    Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ S <;> simp [h]
  rw [h1, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) hR

/-- The pair sum over `G` minus the pair sum over `S ⊆ G`, written as a sum over the pairs of `G`. -/
theorem trp_pair_split {ι : Type*} [DecidableEq ι] (G S : Finset ι) (hS : S ⊆ G) (f : ι → ι → ℝ) :
    ∑ i ∈ G, ∑ j ∈ G.erase i, f i j - ∑ i ∈ S, ∑ j ∈ S.erase i, f i j =
      ∑ i ∈ G, ∑ j ∈ G.erase i, (f i j - if i ∈ S then (if j ∈ S then f i j else 0) else 0) := by
  have hGS : ∀ i, (G.erase i) ∩ S = S.erase i := fun i => by
    ext j
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hj, _⟩, hS'⟩
      exact ⟨hj, hS'⟩
    · rintro ⟨hj, hS'⟩
      exact ⟨⟨hj, hS hS'⟩, hS'⟩
  have key : ∑ i ∈ G, ∑ j ∈ G.erase i, (if i ∈ S then (if j ∈ S then f i j else 0) else 0)
      = ∑ i ∈ S, ∑ j ∈ S.erase i, f i j := by
    have inner : ∀ i, ∑ j ∈ G.erase i, (if i ∈ S then (if j ∈ S then f i j else 0) else 0)
        = if i ∈ S then ∑ j ∈ S.erase i, f i j else 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, if_true]
        rw [← hGS i, ← Finset.sum_ite_mem]
      · simp [hi]
    simp only [inner]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS]
  rw [← key, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_sub_distrib]

/-- Bound on the difference of pair sums: at most `2 R |Sᶜ|` when the rows and columns of the
dominating kernel `b` have sums at most `R`. -/
theorem trp_pair_bound {ι : Type*} [DecidableEq ι] [Fintype ι] (G S : Finset ι) (hS : S ⊆ G)
    (f b : ι → ι → ℝ) (hfb : ∀ i ∈ G, ∀ j ∈ G.erase i, |f i j| ≤ b i j) (hb : ∀ i j, 0 ≤ b i j)
    {R : ℝ} (hR : 0 ≤ R) (hrow : ∀ i ∈ G, ∑ j ∈ G.erase i, b i j ≤ R)
    (hcol : ∀ j ∈ G, ∑ i ∈ G.erase j, b i j ≤ R) :
    |∑ i ∈ G, ∑ j ∈ G.erase i, f i j - ∑ i ∈ S, ∑ j ∈ S.erase i, f i j| ≤ 2 * R * (Sᶜ.card : ℝ) := by
  rw [trp_pair_split G S hS f]
  set A : ι → ι → ℝ := fun i j => if i ∈ S then 0 else b i j with hA
  set B : ι → ι → ℝ := fun i j => if j ∈ S then 0 else b i j with hB
  have hAB : ∀ i ∈ G, ∀ j ∈ G.erase i,
      |f i j - (if i ∈ S then (if j ∈ S then f i j else 0) else 0)| ≤ A i j + B i j := by
    intro i hi j hj
    have hfij := hfb i hi j hj
    have hb0 := hb i j
    by_cases hiS : i ∈ S <;> by_cases hjS : j ∈ S <;> simp only [hA, hB, hiS, hjS, if_true, if_false] <;>
      simp only [sub_zero, sub_self, abs_zero] <;> linarith
  have hsplitA : ∀ i ∈ G, ∑ j ∈ G.erase i, A i j ≤ (if i ∈ S then (0:ℝ) else R) := by
    intro i hi
    by_cases hiS : i ∈ S
    · rw [if_pos hiS]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro j _
      simp [hA, hiS]
    · rw [if_neg hiS]
      calc ∑ j ∈ G.erase i, A i j = ∑ j ∈ G.erase i, b i j :=
            Finset.sum_congr rfl fun j _ => by simp [hA, hiS]
        _ ≤ R := hrow i hi
  have hsplitB : ∀ j ∈ G, ∑ i ∈ G.erase j, B i j ≤ (if j ∈ S then (0:ℝ) else R) := by
    intro j hj
    by_cases hjS : j ∈ S
    · rw [if_pos hjS]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro i _
      simp [hB, hjS]
    · rw [if_neg hjS]
      calc ∑ i ∈ G.erase j, B i j = ∑ i ∈ G.erase j, b i j :=
            Finset.sum_congr rfl fun i _ => by simp [hB, hjS]
        _ ≤ R := hcol j hj
  have hcomm : ∑ i ∈ G, ∑ j ∈ G.erase i, B i j = ∑ j ∈ G, ∑ i ∈ G.erase j, B i j :=
    Finset.sum_comm' (t' := G) (s' := fun j => G.erase j)
      (fun x y => by simp only [Finset.mem_erase, ne_comm]; tauto)
  calc |∑ i ∈ G, ∑ j ∈ G.erase i, (f i j - if i ∈ S then (if j ∈ S then f i j else 0) else 0)|
      ≤ ∑ i ∈ G, ∑ j ∈ G.erase i, |f i j - (if i ∈ S then (if j ∈ S then f i j else 0) else 0)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ G, ∑ j ∈ G.erase i, (A i j + B i j) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hAB i hi j hj
    _ = (∑ i ∈ G, ∑ j ∈ G.erase i, A i j) + ∑ i ∈ G, ∑ j ∈ G.erase i, B i j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    _ ≤ (Sᶜ.card : ℝ) * R + (Sᶜ.card : ℝ) * R := by
        rw [hcomm]
        apply add_le_add
        · exact (Finset.sum_le_sum hsplitA).trans (trp_sum_ite_le G S hR)
        · exact (Finset.sum_le_sum hsplitB).trans (trp_sum_ite_le G S hR)
    _ = 2 * R * (Sᶜ.card : ℝ) := by ring

end ChaosF.Proofs
