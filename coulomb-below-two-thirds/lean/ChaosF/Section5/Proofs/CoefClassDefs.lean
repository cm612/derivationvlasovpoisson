module
public import ChaosF.Section5.Proofs.CoefNearImpulse

@[expose] public section
namespace ChaosF.Proofs
open ChaosF.S5

noncomputable def coefExteriorCap (Cf CM : ℝ) (N : ℕ) : ℝ :=
  max 1 CM*(16+2*Cf)*(charge N*scH N/scd N^2)

noncomputable def coefNearKernel (χ : ℝ→ℝ) (E : Env) (N : ℕ) (Cf CM t : ℝ) (x y : Phase) : ℝ :=
  min (tStar N+coefExteriorCap Cf CM N) (max 1 CM*coefNearAbs χ E N (scH N) (scd N) t x y)

end ChaosF.Proofs
