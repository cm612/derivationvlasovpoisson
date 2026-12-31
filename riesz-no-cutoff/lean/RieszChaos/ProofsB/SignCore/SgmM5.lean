module

public import RieszChaos.ProofsB.SignCore.SgmM3

/-! C1 `sgmc_meas`, as stated in SgmCSkel. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- C1. Measurability of the functions of the configuration. -/
theorem sgmc_meas (D : CutTrial) {N r : ℕ} (hN : 1 ≤ N) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 D.T)
    (blocks : Fin r → SignBlock N) (hb : SgmcMult D blocks) (u : Fin r → ℝ) (κ δ₀ C : ℝ) (m : ℕ) :
    Measurable (sgmcMain D κ δ₀ C m n blocks s u) ∧ MeasurableSet (sgmGood D N s δ₀) :=
  sgmm_meas_profile D hN n hs blocks hb u κ δ₀ C m

end RieszChaos.ProofsB
