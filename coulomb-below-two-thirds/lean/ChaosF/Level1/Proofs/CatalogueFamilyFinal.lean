module

public import ChaosF.Level0.Proofs.DisjointWitness
public import ChaosF.Level1.Proofs.CatalogueFamily

@[expose] public section

/-! `catalogue_family_tail`: the disjoint witness estimate and `m^b / b! ≤ e^{-b}` for `e² m ≤ b`. -/

open MeasureTheory
namespace ChaosF.Proofs
universe u v

theorem pow_div_factorial_le_exp_neg {m : ℝ} {b : ℕ} (hm : 0 ≤ m) (_ : 1 ≤ b) (h : Real.exp 2 * m ≤ b) :
    m ^ b / (b.factorial : ℝ) ≤ Real.exp (-(b : ℝ)) := by
  have hf : (0 : ℝ) < b.factorial := by exact_mod_cast b.factorial_pos
  have h1 : (b : ℝ) ^ b / b.factorial ≤ Real.exp b := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg b) b
  have h2 : (Real.exp 2 * m) ^ b ≤ (b : ℝ) ^ b := pow_le_pow_left₀ (by positivity) h b
  have h3 : Real.exp 2 ^ b = Real.exp b * Real.exp b := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  have h4 : Real.exp b * Real.exp b * (m ^ b / b.factorial) ≤ Real.exp b := by
    refine le_trans ?_ h1
    rw [← h3, ← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right h2 hf.le
  have he := Real.exp_pos (b : ℝ)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ he]
  nlinarith

theorem catalogue_family_tail_final {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    {Fam : Type} [Fintype Fam] {ι : Type v} [Fintype ι] (support : Fam → ι → Finset (Fin N))
    (W : Fam → ι → Set (Fin N → α)) (hW : ∀ c a, MeasurableSet (W c a))
    (hdep : ∀ c a (Z Z' : Fin N → α), (∀ i ∈ support c a, Z i = Z' i) → (Z ∈ W c a ↔ Z' ∈ W c a))
    {m : ℝ} {b : ℕ} (hb : 1 ≤ b) (hmean : ∀ c, ∑ a, ((Measure.pi fun _ : Fin N => μ) (W c a)).toReal ≤ m)
    (hmb : Real.exp 2 * m ≤ b) :
    (Measure.pi fun _ : Fin N => μ)
        {Z | ∃ c : Fam, ∃ s : Finset ι, s.card = b ∧ (s : Set ι).PairwiseDisjoint (support c) ∧ ∀ a ∈ s, Z ∈ W c a} ≤
      ENNReal.ofReal ((Fintype.card Fam : ℝ) * Real.exp (-(b : ℝ))) :=
  catalogue_family_tail_proof μ support W hW hdep hb hmean hmb
    (fun c => disjoint_witness_tail_proof μ (support c) (W c) (hW c) (hdep c) b)
    (fun h0 h1 h => pow_div_factorial_le_exp_neg h0 h1 h)

end ChaosF.Proofs
