module

public import ChaosF.Section7.Proofs.ArrRepeatDegree

/-! # Price degree on every frozen list -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem arr_step_degree (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) :
    OnArray P Bs T pad Cf cf a fun F L b Z _ A _ S₀ _ => ∀ i ∈ S₀,
      (((S₀.erase i).filter fun k => L.I.near F.E b (Z i) (Z k)).card:ℝ) ≤ A := by
  intro Cl ml Ct mt
  refine ⟨|Cl|+1,1,by positivity,one_pos,ml,0,?_⟩
  intro F N L b _ h _
  refine ⟨univ,⟨MeasurableSet.univ,by simp⟩,?_⟩
  intro Z _ S₀ hp _
  have hl := st_logScale_one h.two
  have hl' : 0 ≤ logScale N := by linarith
  have ht : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨∅,by simp only [Finset.card_empty,Nat.cast_zero]; positivity,?_⟩
  intro S _ i hi
  exact (hp.degree i hi).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self Cl).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))

end ChaosF.Proofs
