module

public import ChaosF.Section3.Proofs.WsFinal
public import ChaosF.Section3.Proofs.WsKernel
public import ChaosF.Section3.Proofs.WsJump
public import ChaosF.Section3.Proofs.WsRed2
public import ChaosF.Section3.Proofs.WsHessC
public import ChaosF.Section3.Proofs.WbAll

/-! # Part F, `sel:signed` and `III:cor:bumps`: the uniform signed work estimate, final assembly -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

theorem ws_signed_all : Work.SignedUnif := ws_signed_of ws_kernel ws_jump ws_red ws_hess

end ChaosF.Proofs
