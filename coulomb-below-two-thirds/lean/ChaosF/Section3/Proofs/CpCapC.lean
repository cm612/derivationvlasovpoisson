module

public import ChaosF.Section3.Proofs.CpCapA

/-! # Part F, Section 3: `capacity_of`, the absorption (FILE CpCapC, prefix `cp_cap_`)

`cp_cap_absorb`: an integral `I ≥ 0` with `I ≤ M₁ I + M₂`, `M₁ ≤ 1/2`, is at most `2 M₂`. This is the
step which absorbs the pair term of `cp_pre` (with coefficient `C Λ² κ ≤ 1/2`) into the left side. -/

@[expose] public section

namespace ChaosF.Proofs

/-- Absorption of the quadratic term: `I ≤ M₁ I + M₂` with `0 ≤ I` and `M₁ ≤ 1/2` gives `I ≤ 2 M₂`. -/
lemma cp_cap_absorb {I M₁ M₂ : ℝ} (hI : 0 ≤ I) (hM : M₁ ≤ 1 / 2) (h : I ≤ M₁ * I + M₂) :
    I ≤ 2 * M₂ := by
  nlinarith

end ChaosF.Proofs
