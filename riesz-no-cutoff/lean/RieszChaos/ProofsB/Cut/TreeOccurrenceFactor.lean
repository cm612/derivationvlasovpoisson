module

public import RieszChaos.ProofsB.Cut.TreeMultiShell

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

/-- Split the occurrences into retained predictions, pairs in repeated
seeds, and discarded predictions. Pairing is at the occurrence level,
so predictions repeated more than twice may pay further discard costs. -/
theorem cut_tree_occurrence_factor {Ω ι P S E : Type*} [Fintype ι] [Fintype P]
    [Fintype S] [Fintype E]
    (code : (P ⊕ ((S × Bool) ⊕ E)) ≃ ι)
    (A : ι → Ω → ℝ≥0∞) (B : S → Ω → ℝ≥0∞)
    (D : ℝ≥0∞) (z : Ω)
    (hS : ∀ a b, A (code (Sum.inr (Sum.inl (a,b)))) z = B a z)
    (hE : ∀ a, A (code (Sum.inr (Sum.inr a))) z ≤ D) :
    (∏ a, A a z) ≤ D^Fintype.card E *
      ((∏ a : P, A (code (Sum.inl a)) z) * ∏ a : S, (B a z)^2) := by
  rw [← code.prod_comp (fun a => A a z),Fintype.prod_sum_type,Fintype.prod_sum_type,
    Fintype.prod_prod_type]
  simp only [hS,Finset.prod_const,Finset.card_univ,Fintype.card_bool]
  rw [← mul_assoc,mul_comm (D^Fintype.card E)]
  apply mul_le_mul' le_rfl
  exact Finset.prod_le_pow_card _ _ _ (fun a _ => hE a)

end RieszChaos.ProofsB
