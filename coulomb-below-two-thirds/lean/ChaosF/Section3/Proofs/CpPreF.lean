module

public import ChaosF.Section3.Proofs.CpPreB
public import ChaosF.Section3.Proofs.CpBalB

/-! # Part F, Section 3: the balance hypothesis of `cp_pre` holds -/

@[expose] public section

namespace ChaosF.Proofs

theorem cp_balStmt : cp_BalStmt := cp_balance

end ChaosF.Proofs
