module
public import ChaosF.Section5.Proofs.CanonListSetup

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- Intersect three events while retaining the original likelihood exponent. -/
theorem signed_three_good {N : ℕ} (hN : 2 ≤ N) (a : ℝ) (μ : Measure (Config N)) (A B C : Set (Config N))
    (hA : SampleGood (a+2) 1 μ A) (hB : SampleGood (a+2) 1 μ B) (hC : SampleGood (a+2) 1 μ C) :
    SampleGood a 1 μ ((A∩B)∩C) := by
  have heq : a+2=(a+1)+1 := by ring
  rw [heq] at hA hB hC
  have hC' : SampleGood (a+1) 1 μ C := by
    refine ⟨hC.1,hC.2.trans ?_⟩
    simp only [one_mul]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) (by unfold likelihoodScale; positivity)
  exact canon_inter_good hN a μ _ _ (canon_inter_good hN (a+1) μ A B hA hB) hC'

end ChaosF.S7
