module

public import RieszChaos.Setting.Measures
public import RieszChaos.Proofs.BeMoments

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace RieszChaos.ProofsB

/-- An injective coordinate projection of a product law has the corresponding
smaller product law. -/
theorem varSup_block_project {N k : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (e : Fin k ↪ Fin N) :
    MeasurePreserving (fun Z : Config N => Z ∘ e) (productMeasure μ N) (productMeasure μ k) :=
  ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply (e i),
    Proofs.be_map_tuple e.injective⟩

/-- Coordinate projections with disjoint ranges are independent under the
product law. -/
theorem varSup_block_indep {N k : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (e g : Fin k ↪ Fin N) (h : Disjoint (Set.range e) (Set.range g)) :
    IndepFun (fun Z : Config N => Z ∘ e) (fun Z : Config N => Z ∘ g) (productMeasure μ N) := by
  let S := Finset.univ.map e
  let T := Finset.univ.map g
  have hST : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun i hiS hiT => ?_
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hiS
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hiT
    exact Set.disjoint_left.mp h ⟨a, ha⟩ ⟨b, hb⟩
  have hind : iIndepFun (fun (i : Fin N) (Z : Config N) => Z i) (productMeasure μ N) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hfin := hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  let left (Z : S → Phase) (i : Fin k) : Phase :=
    Z ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩
  let right (Z : T → Phase) (i : Fin k) : Phase :=
    Z ⟨g i, Finset.mem_map_of_mem g (Finset.mem_univ i)⟩
  exact hfin.comp
    (show Measurable left from measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
    (show Measurable right from measurable_pi_iff.mpr fun _ => measurable_pi_apply _)

end RieszChaos.ProofsB
