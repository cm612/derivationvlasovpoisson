module

public import RieszChaos.ProofsB.Cut.CoulCases
public import RieszChaos.ProofsB.Cut.DiscardMixtureClose
public import RieszChaos.ProofsB.Cut.CutMicroOfSign
public import RieszChaos.ProofsB.OrdMicro.OrdCoulAssemble
public import RieszChaos.ProofsB.OrdMicro.OrdE8a

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- The Coulomb part of `lem:micro` for the fixed-law score trials. The only transport input is
`cut_transport_at` for the score trial itself. -/
theorem ord_micro_coulomb (hgood : cut_forest_mixture cut_mix_good_at) (signed : cut_signed_rows)
    (hT : ∀ D : CutTrial, (∃ f, StrongProfile D.α D.T f ∧ (∀ N, D.F N = f) ∧ D.g = f ∧
      ∀ N, D.a N = velocityScore f) → cut_transport_at D) : cut_coulomb := by
  intro T f hf S hS
  obtain ⟨χ,hχ⟩ := exists_smoothCutoff
  obtain ⟨D,hD,hα,hr,hT',hg,hDS⟩ := cut_coul_score_trial hf χ hχ S hS
  have ha := ord_E8a hgood signed D (hT D ⟨D.g, hD.1, hD.2.1, rfl, hD.2.2⟩)
  have h := ord_coulomb_assemble D hD hα hr ha cut_E8b_proof
  rw [hT',hg,hDS] at h
  obtain ⟨P,hm,ht,hb,hi,he⟩ := h
  refine ⟨P,hm,ht,hb,hi,fun ε hε => ?_⟩
  obtain ⟨C,hC,H⟩ := he ε hε
  refine ⟨C,hC,H.mono fun N hN => sSup_le ?_⟩
  rintro _ ⟨t,rfl⟩
  exact ENNReal.ofReal_le_ofReal (hN t t.property)

end RieszChaos.ProofsB
