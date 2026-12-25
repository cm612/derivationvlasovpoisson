module

public import ChaosF.Section3.Proofs.WbFinal
public import ChaosF.Section3.Proofs.WbWin
public import ChaosF.Section3.Proofs.WbPack
public import ChaosF.Section3.Proofs.WbSplit
public import ChaosF.Section3.Proofs.WbSplit2
public import ChaosF.Section3.Proofs.WbMass
public import ChaosF.Section3.Proofs.WbBump
public import ChaosF.Section3.Proofs.WbScore

/-! # Part F, `III:cor:bumps`: the uniform score bumps from the two uniform work estimates -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

theorem wb_score_all (hF : Work.FixedUnif) (hS : Work.SignedUnif) : Work.ScoreBumpsUnif :=
  wb_score_of wb_win wb_pack wb_price wb_split wb_mass wb_bump wb_score hF hS

end ChaosF.Proofs
