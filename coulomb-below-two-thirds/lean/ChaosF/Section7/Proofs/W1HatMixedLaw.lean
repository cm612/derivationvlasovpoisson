module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sub

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

/-- In a finite independent sample, replacing just one coordinate
by a law dominated by D times the ordinary law costs exactly D.
This is applied only to the frozen local coarse precursor, not to
the configuration-dependent translated hit. -/
theorem w1_hat_one_coord_dom {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (i₀ : ι) (D : ℝ≥0∞) (hD : D≠0) (hDt : D≠⊤) (h : ν≤D • μ)
    (E : Set (ι→α)) (hE : MeasurableSet E) :
    (Measure.pi fun i : ι=>if i=i₀ then ν else μ) E≤D*(Measure.pi fun _ : ι=>μ) E := by
  classical
  let ρ := D • μ - ν
  haveI : IsFiniteMeasure (D • μ) := ⟨by rw [smul_apply,measure_univ]; change D*1<⊤; rw [mul_one]; exact lt_top_iff_ne_top.mpr hDt⟩
  haveI : IsFiniteMeasure ρ := isFiniteMeasure_of_le (D • μ) Measure.sub_le
  have hρ : ν+ρ=D • μ := by rw [add_comm]; exact Measure.sub_add_cancel_of_le h
  let m : ι→Measure α := fun i=>if i=i₀ then ν else μ
  let r : ι→Measure α := fun i=>if i=i₀ then ρ else μ
  let c : ι→Measure α := fun i=>if i=i₀ then D • μ else μ
  letI (i : ι) : IsFiniteMeasure (m i) := by unfold m; split_ifs <;> infer_instance
  letI (i : ι) : IsFiniteMeasure (r i) := by unfold r; split_ifs <;> infer_instance
  letI (i : ι) : IsFiniteMeasure (c i) := by unfold c; split_ifs <;> infer_instance
  have hsum : Measure.pi c=Measure.pi m+Measure.pi r := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.add_apply,Measure.pi_pi,Measure.pi_pi]
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
        ←Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
        ←Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hc : (∏ i∈Finset.univ.erase i₀,c i (s i))=∏ i∈Finset.univ.erase i₀,μ (s i) := by
      exact Finset.prod_congr rfl fun i hi=>by simp [c,(Finset.mem_erase.mp hi).1]
    have hm : (∏ i∈Finset.univ.erase i₀,m i (s i))=∏ i∈Finset.univ.erase i₀,μ (s i) := by
      exact Finset.prod_congr rfl fun i hi=>by simp [m,(Finset.mem_erase.mp hi).1]
    have hr : (∏ i∈Finset.univ.erase i₀,r i (s i))=∏ i∈Finset.univ.erase i₀,μ (s i) := by
      exact Finset.prod_congr rfl fun i hi=>by simp [r,(Finset.mem_erase.mp hi).1]
    rw [hc,hm,hr,show c i₀=D • μ by simp [c],show m i₀=ν by simp [m],show r i₀=ρ by simp [r],
      ←add_mul,←Measure.add_apply,hρ]
  have hscale : Measure.pi c=D • (Measure.pi fun _ : ι=>μ) := by
    apply Measure.pi_eq
    intro s hs
    rw [smul_apply,Measure.pi_pi]
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i₀),
        ←Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    have hc : (∏ i∈Finset.univ.erase i₀,c i (s i))=∏ i∈Finset.univ.erase i₀,μ (s i) := by
      exact Finset.prod_congr rfl fun i hi=>by simp [c,(Finset.mem_erase.mp hi).1]
    rw [hc,show c i₀=D • μ by simp [c],smul_apply]
    exact (mul_assoc D _ _).symm
  have hh : Measure.pi m≤D • (Measure.pi fun _ : ι=>μ) := by
    rw [←hscale,hsum]
    exact Measure.le_add_right le_rfl
  exact hh E

end ChaosF.Proofs
