module

public import RieszChaos.ProofsB.OrdMicro.OrdMicroCoul
public import RieszChaos.ProofsB.OrdMicro.OrdSubUpper
public import RieszChaos.ProofsB.OrdMicro.OrdSymbolEnd
public import RieszChaos.ProofsB.SignCore.CutMicroClosed

/-! # `lem:micro` for one fixed law, from the transport estimate of the same trial

For the score of the law itself only the transport estimate of the score trials enters. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

theorem ord_coulomb_closed (hT : ∀ D : CutTrial, cut_is_score D → cut_transport_at D) : cut_coulomb :=
  ord_micro_coulomb cut_good_closed cut_signed_all fun D ⟨_, h1, h2, h3, h4⟩ =>
    hT D (by subst h3; exact ⟨h1, h2, h4⟩)

theorem ord_upper_closed (hT : ∀ D : CutTrial, cut_is_score D → cut_transport_at D) : cut_upper :=
  ord_micro_upper cut_good_closed cut_signed_all (fun D ⟨_, h1, h2, h3, h4⟩ =>
    hT D (by subst h3; exact ⟨h1, h2, h4⟩))
    (fun D hd _ hα => cut_outer_last_score D hd hα)

/-- The general symbols: only the transport estimate of the symbol trials enters. -/
theorem ord_symbol_closed (hT : ∀ D : CutTrial, D.α = 2 → (∀ N, D.F N = D.g) → BaseProfile D.α D.T D.g →
    (∃ A, UniformPolynomialSymbolBounds D.T A ∧ ∀ N, D.a N = A) → cut_transport_at D) : cut_symbol :=
  ord_micro_symbol cut_good_closed cut_signed_all hT cut_sym_mid_closed

end RieszChaos.ProofsB
