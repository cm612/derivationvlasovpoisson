module

public import RieszChaos.ProofsB.SignCore.SgeFactorMixCore
public import RieszChaos.ProofsB.SignCore.SgeMixTransport
public import RieszChaos.ProofsB.SignCore.SgeInitialLog

@[expose] public section

open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The flat mixture is positive and smooth, with global log-jet bounds. -/
theorem sge_factor_mix_log (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (J : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    (∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T,
      (∀ z, 0 < D.F N t z) ∧ ContDiff ℝ ∞ (D.F N t)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z,
      ∀ j : ℕ, 1 ≤ j → j ≤ J →
        ‖iteratedFDeriv ℝ j (fun w => Real.log (D.F N t w)) z‖ ≤ C * (N : ℝ)^κ :=
  sge_factor_mix_log_of_initial D (sge_initial_log D hm) (sge_mix_transport D hm) J hκ

#print axioms sge_factor_mix_log

end RieszChaos.ProofsB
