module

public import RieszChaos.ProofsB.SignCore.SgmDefs

/-! # Restriction to a common particle threshold -/
@[expose] public section
namespace RieszChaos.ProofsB

def sgeRestrict {D : CutTrial} {r N₀ n : ℕ} (p : SgmPar D r N₀) (hn : n ≤ N₀) :
    SgmPar D r n :=
  ⟨p.N, ⟨hn.trans p.hN.1,p.hN.2⟩, p.s,p.hs,p.blocks,p.disj,p.u,p.hu,p.Z⟩

end RieszChaos.ProofsB
