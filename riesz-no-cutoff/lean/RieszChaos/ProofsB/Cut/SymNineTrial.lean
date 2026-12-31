module
public import RieszChaos.ProofsB.Cut.SymMidTrial

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_sym_nine_trial
    (H : ∀ D R, cut_sym_data D R →
      cut_nine_input D (cut_nine_symbol_source D.T D.g (D.a 0) D.χ R)) :
    cut_nine_symbol_rows := by
  intro T f hf hp a ha χ hχ S hS R hr
  obtain ⟨D,hα,_,ht,hg,hs,hc,hF,hA⟩ := cut_symbol_trial hf hp a ha χ hχ S hS
  refine ⟨D,ht,hs,hF,?_⟩
  have ha0 := hA 0
  subst T f χ a
  exact H D R ⟨hα,hf,hp,hF,ha,hr⟩

end RieszChaos.ProofsB
