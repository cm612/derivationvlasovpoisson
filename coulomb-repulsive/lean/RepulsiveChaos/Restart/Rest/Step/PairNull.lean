module
public import RepulsiveChaos.Restart.Rest.Coefficient.Assembly
public import Mathlib.Probability.Independence.Basic

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical ProbabilityTheory
open scoped ENNReal

/-- The map of two distinct coordinates of the product law is the
independent product of the reference mark law. -/
theorem pair_projection_law {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (i j : Fin N) (hij : i≠j) :
    (Measure.pi fun _ : Fin N=>μ).map (fun Z : Config N=>(Z i,Z j))=μ.prod μ := by
  have h : iIndepFun (fun (i : Fin N) (Z : Config N)=>Z i) (Measure.pi fun _ : Fin N=>μ) :=
    iIndepFun_pi (X:=fun _ : Fin N => (id : Phase → Phase)) (fun _=>measurable_id.aemeasurable)
  have hh := (h.indepFun hij).map_prod_eq_prod_map_map
    ((measurable_pi_apply i).aemeasurable) ((measurable_pi_apply j).aemeasurable)
  rw [(measurePreserving_eval (fun _ : Fin N=>μ) i).map_eq,
      (measurePreserving_eval (fun _ : Fin N=>μ) j).map_eq] at hh
  exact hh

/-- RT3, exact blueprint: all distinct pairs avoid a possibly
nonmeasurable exceptional null set, on a single measurable conull set. -/
theorem pairs_avoid_null {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (Ex : Set (Phase × Phase))
    (hEx : (μ.prod μ) Ex = 0) :
    ∃ Bad : Set (Config N), MeasurableSet Bad ∧ (Measure.pi (fun _ : Fin N => μ)) Bad = 0 ∧
      ∀ Z, Z ∉ Bad → ∀ i j : Fin N, i ≠ j → (Z i, Z j) ∉ Ex := by
  obtain ⟨E,hsub,hEm,hE⟩ := exists_measurable_superset_of_null hEx
  let A := fun e : Fin N × Fin N => if e.1=e.2 then ∅ else (fun Z : Config N=>(Z e.1,Z e.2)) ⁻¹' E
  have hm (e : Fin N × Fin N) : MeasurableSet (A e) := by
    unfold A
    split_ifs
    · exact MeasurableSet.empty
    · exact ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2)) hEm
  have hnull (e : Fin N × Fin N) : (Measure.pi fun _ : Fin N=>μ) (A e)=0 := by
    unfold A
    split_ifs with h
    · exact measure_empty
    · rw [← Measure.map_apply ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2)) hEm,
        pair_projection_law μ e.1 e.2 h,hE]
  refine ⟨⋃ e,A e,MeasurableSet.iUnion hm,measure_iUnion_null hnull,?_⟩
  intro Z hZ i j hij he
  apply hZ
  refine mem_iUnion.mpr ⟨(i,j),?_⟩
  simpa [A,hij] using hsub he

end RepulsiveChaos.RestartRest
