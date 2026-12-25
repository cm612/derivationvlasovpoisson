module
public import ChaosF.Section7.Proofs.SignedImpulseRates

@[expose] public section
namespace ChaosF.S7
open S6

/-- The outer likelihood scale is no larger than the concentration
scale, which therefore also pays for the omitted survivor labels. -/
theorem signed_outer_likelihood_le_pPlus {N : ℕ} (L : Restart N) (hL : L.Outer) (hN : 1 ≤ N) :
    1 ≤ likelihoodScale N ∧ likelihoodScale N ≤ pPlus L.I.h N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hpn : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow hn (by norm_num [eta])
  have hh : 0 ≤ L.I.h := by rw [hL.1]; unfold sch1 powScale; positivity
  have hhc : 0 ≤ hc L.I.h N := by unfold hc scD scW powScale; positivity
  refine ⟨hpn,?_⟩
  unfold pPlus muPlus
  exact le_mul_of_one_le_right (by linarith) (by linarith [div_nonneg hh hhc])

end ChaosF.S7
