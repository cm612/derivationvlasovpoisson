module
public import ChaosF.Section6.Proofs.CurrentConfidence
public import ChaosF.Section6.PredDefs

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical ChaosF.S6
open scoped ENNReal

/-- Intersect the two measurable offset events at both levels, keeping
the same coarse array and offsets for the two comparisons. -/
theorem current_offgood_and {F : Pred} {N : ℕ} {s a : ℝ}
    (hp : 1≤likelihoodScale N) {Q Q' : Config N→(Fin N→Pos)→Prop}
    (h : F.OffGood N s (a+1) Q) (h' : F.OffGood N s (a+1) Q') :
    F.OffGood N s a (fun Zh ξ=>Q Zh ξ ∧ Q' Zh ξ) := by
  obtain ⟨G,hGm,hG,Gh,hGhm,hGhb,hGin⟩ := h
  obtain ⟨J,hJm,hJ,Jh,hJhm,hJhb,hJin⟩ := h'
  refine ⟨G∩J,hGm.inter hJm,fun x hx=>⟨hG x hx.1,hJ x hx.2⟩,
    Gh∩Jh,hGhm.inter hJhm,?_,?_⟩
  · rw [Set.compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add hGhb hJhb).trans (current_two_exp hp))
  · intro Zh hZh
    have he : {ξ | (Zh,ξ)∉G∩J}={ξ | (Zh,ξ)∉G}∪{ξ | (Zh,ξ)∉J} := by
      ext ξ
      simp only [mem_setOf_eq,mem_inter_iff,not_and_or,mem_union]
    rw [he]
    exact (measure_union_le _ _).trans ((add_le_add (hGin Zh hZh.1) (hJin Zh hZh.2)).trans (current_two_exp hp))

end ChaosF.Proofs
