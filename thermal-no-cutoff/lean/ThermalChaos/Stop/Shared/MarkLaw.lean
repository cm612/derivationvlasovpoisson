module
public import ThermalChaos.Stop.Defs
public import ThermalChaos.Setting.Equilibrium.Gaussian
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Condition a product on one coordinate, with no assumption on the others. -/
theorem lintegral_pi_update {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (N : ℕ) (μ : Fin N→Measure α) [∀ i, SigmaFinite (μ i)] (i : Fin N)
    (f : (Fin N→α)→ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ X,f X ∂Measure.pi μ =
      ∫⁻ y,∫⁻ X,f X ∂Measure.pi (Function.update μ i (Measure.dirac y)) ∂μ i := by
  classical
  cases N with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>α) i
    let ν := Measure.pi (fun j : Fin n=>μ (i.succAbove j))
    have hmp := measurePreserving_piFinSuccAbove μ i
    have hmp' := hmp.symm e
    have h1 : (∫⁻ X,f X ∂Measure.pi μ)=∫⁻ y,∫⁻ Y,f (e.symm (y,Y)) ∂ν ∂μ i := by
      rw [←hmp'.lintegral_comp' hf.aemeasurable]
      exact lintegral_prod _ ((hf.comp e.symm.measurable).aemeasurable)
    rw [h1]
    apply lintegral_congr
    intro y
    let μ' := Function.update μ i (Measure.dirac y)
    letI : ∀ j, SigmaFinite (μ' j) := fun j=>by
      by_cases h : j=i
      · subst j;simpa [μ'] using (inferInstance : SigmaFinite (Measure.dirac y))
      · simpa [μ',Function.update_of_ne h] using (inferInstance : SigmaFinite (μ j))
    have h' : MeasurePreserving e (Measure.pi μ') ((Measure.dirac y).prod ν) := by
      have hh := measurePreserving_piFinSuccAbove μ' i
      have hi : μ' i=Measure.dirac y := Function.update_self _ _ _
      have hj (j : Fin n) : μ' (i.succAbove j)=μ (i.succAbove j) := Function.update_of_ne (Fin.succAbove_ne _ _) _ _
      simpa only [hi,hj] using hh
    have hh := (h'.symm e).lintegral_comp' hf.aemeasurable
    change (∫⁻ z,f (e.symm z) ∂(Measure.dirac y).prod ν)=∫⁻ X,f X ∂Measure.pi μ' at hh
    rw [lintegral_prod (fun z : α×(Fin n→α)=>f (e.symm z)) ((hf.comp e.symm.measurable).aemeasurable)] at hh
    rw [lintegral_dirac] at hh
    exact hh

noncomputable def markLawOn (g : Geometry) (ρ : Position g→ℝ) {N : ℕ} (S : Finset (Fin N))
    (x : Fin N→Position g) : Measure (Fin N→Position g) :=
  Measure.pi fun i=>if i∈S then Measure.dirac (x i) else mu g ρ

theorem markLawOn_probability (g : Geometry) (C : ℝ) (ρ : Position g→ℝ)
    (hρ : probabilityDensity g C ρ) {N : ℕ} (S : Finset (Fin N)) (x : Fin N→Position g) :
    IsProbabilityMeasure (markLawOn g ρ S x) := by
  letI := EquilibriumProofs.mu_probability_proof g C ρ hρ
  letI : ∀ i : Fin N,IsProbabilityMeasure (if i∈S then Measure.dirac (x i) else mu g ρ) := fun i=>by split <;> infer_instance
  unfold markLawOn
  infer_instance

theorem markLawOn_ae (g : Geometry) (C : ℝ) (ρ : Position g→ℝ)
    (hρ : probabilityDensity g C ρ) {N : ℕ} (S : Finset (Fin N)) (x : Fin N→Position g)
    (i : Fin N) (hi : i∈S) : ∀ᵐ X ∂markLawOn g ρ S x,X i=x i := by
  letI := EquilibriumProofs.mu_probability_proof g C ρ hρ
  let μ := fun i : Fin N=>if i∈S then Measure.dirac (x i) else mu g ρ
  letI : ∀ i : Fin N,IsProbabilityMeasure (μ i) := fun i=>by unfold μ;split <;> infer_instance
  have hh : ∀ᵐ y ∂μ i,y=x i := by unfold μ;rw [if_pos hi];simp
  exact Measure.tendsto_eval_ae_ae (μ:=μ) (i:=i) hh

theorem markLawOn_update (g : Geometry) (C : ℝ) (ρ : Position g→ℝ)
    (hρ : probabilityDensity g C ρ) {N : ℕ} (S : Finset (Fin N)) (x : Fin N→Position g)
    (i : Fin N) (hi : i∉S) (f : (Fin N→Position g)→ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ X,f X ∂markLawOn g ρ S x =
      ∫⁻ y,∫⁻ X,f X ∂markLawOn g ρ (insert i S) (Function.update x i y) ∂mu g ρ := by
  classical
  letI := EquilibriumProofs.mu_probability_proof g C ρ hρ
  let μ := fun i : Fin N=>if i∈S then Measure.dirac (x i) else mu g ρ
  letI : ∀ i : Fin N,IsProbabilityMeasure (μ i) := fun i=>by unfold μ;split <;> infer_instance
  have h := lintegral_pi_update N μ i f hf
  have hiμ : μ i=mu g ρ := if_neg hi
  rw [hiμ] at h
  rw [markLawOn,h]
  apply lintegral_congr
  intro y
  have he : Function.update μ i (Measure.dirac y) =
      fun j=>if j∈insert i S then Measure.dirac (Function.update x i y j) else mu g ρ := by
    funext j
    by_cases hj : j=i
    · subst j;simp
    · simp [Function.update_of_ne hj,Finset.mem_insert,hj,μ]
  rw [he]
  rfl

end ThermalChaos.StopProofs
