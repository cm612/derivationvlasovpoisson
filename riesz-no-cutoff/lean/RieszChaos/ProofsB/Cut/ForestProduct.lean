module

public import RieszChaos.Setting.Measures

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

theorem cut_forest_pi_mono {ι α : Type} [Fintype ι] [MeasurableSpace α]
    {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν] (h : μ ≤ ν) :
    (Measure.pi fun _ : ι => μ) ≤ Measure.pi fun _ : ι => ν := by
  have H (n : ℕ) : (Measure.pi fun _ : Fin n => μ) ≤ Measure.pi fun _ : Fin n => ν := by
    induction n with
    | zero => rw [Measure.pi_of_empty _ isEmptyElim,Measure.pi_of_empty _ isEmptyElim]
    | succ n ih =>
      have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm.map_eq
      have h2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm.map_eq
      rw [← h1,← h2]
      exact Measure.map_mono (Measure.prod_mono h ih) (MeasurableEquiv.measurable _)
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft (fun _ : ι => μ) e).map_eq,
      ← (measurePreserving_piCongrLeft (fun _ : ι => ν) e).map_eq]
  exact Measure.map_mono (H _) (MeasurableEquiv.measurable _)

theorem cut_forest_law_le {ι : Type} [Fintype ι] {μ : Measure Phase}
    [SigmaFinite μ] {ν : Measure Pos} [SigmaFinite ν] (h : μ ≤ volume.prod ν) :
    (Measure.pi fun _ : ι => μ) ≤
    Measure.map (fun p : (ι → Pos) × (ι → Pos) => fun a => (p.1 a,p.2 a))
      ((volume : Measure (ι → Pos)).prod (Measure.pi fun _ => ν)) := by
  have hp := (measurePreserving_arrowProdEquivProdArrow Pos Pos ι
    (fun _ => volume) (fun _ => ν)).symm.map_eq
  exact (cut_forest_pi_mono (ι := ι) h).trans_eq hp.symm

end RieszChaos.ProofsB
