module
public import ChaosF.Section7.Proofs.SignedIncrGateMap
public import ChaosF.Section7.Proofs.SignedIncrReferenceLipschitz

@[expose] public section
namespace ChaosF.S7
open Set Metric S6
open CoulombCutoff (Pos)
open scoped ContDiff

local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- Subtracting the fixed endpoint does not affect either comparison
jet or its normalization. -/
theorem signed_incr_normalize_sub_const (Y : Pos → Pos) (v : Pos) (R : ℝ) :
    frozenNormalize R (fun x => Y x-v)=frozenNormalize R Y := by
  funext x
  simp only [frozenNormalize]
  congr 1
  abel

end ChaosF.S7
