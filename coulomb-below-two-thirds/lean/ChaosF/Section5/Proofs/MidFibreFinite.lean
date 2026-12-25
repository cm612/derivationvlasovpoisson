module
public import ChaosF.Section5.Proofs.MidFibreTails

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal

/-- Reindex the polynomial signed tail to a finite colour class,
including the empty class. -/
theorem mid_signed_tail_fintype {α : Type} [MeasurableSpace α] {ι : Type} [Fintype ι]
    (μ : ι→Measure α) [∀ i,IsProbabilityMeasure (μ i)]
    (X : ι→α→ℝ) (ell L : ℝ) (hell : 0≤ell)
    (hX : ∀ i,Integrable (X i) (μ i) ∧ Integrable (fun x=>(X i x)^2) (μ i) ∧ (∫ x,X i x ∂(μ i))=0) :
    (Measure.pi μ) {Z | (∀ i,|ell*X i (Z i)|≤1) ∧ L≤|∑ i,X i (Z i)|}≤
      2*ENNReal.ofReal (Real.exp (2*ell^2*(∑ i,∫ x,(X i x)^2 ∂(μ i))-ell*L)) := by
  let e := (Fintype.equivFin ι).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι=>α) e
  let X' := fun i=>X (e i)
  let μ' := fun i=>μ (e i)
  letI : ∀ i,IsProbabilityMeasure (μ' i) := fun i=>inferInstanceAs (IsProbabilityMeasure (μ (e i)))
  let B := {Z : ι→α | (∀ i,|ell*X i (Z i)|≤1) ∧ L≤|∑ i,X i (Z i)|}
  let B' := {Z : Fin (Fintype.card ι)→α | (∀ i,|ell*X' i (Z i)|≤1) ∧ L≤|∑ i,X' i (Z i)|}
  have hpre : E ⁻¹' B=B' := by
    ext Z
    have hE (i : Fin (Fintype.card ι)) : E Z (e i)=Z i := by
      simp [E,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft]
    have hs : (∑ i,X i (E Z i))=∑ i,X' i (Z i) := by
      rw [←e.sum_comp (fun i=>X i (E Z i))]
      simp only [X',hE]
    change ((∀ i,|ell*X i (E Z i)|≤1) ∧ L≤|∑ i,X i (E Z i)|)↔((∀ i,|ell*X' i (Z i)|≤1) ∧ L≤|∑ i,X' i (Z i)|)
    rw [hs]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h i
      simpa only [X',←hE i] using h (e i)
    · intro h i
      have hh := h (e.symm i)
      change |ell*X (e (e.symm i)) (Z (e.symm i))|≤1 at hh
      rw [e.apply_symm_apply] at hh
      simpa only [←hE (e.symm i),e.apply_symm_apply] using hh
  have hmp := measurePreserving_piCongrLeft (fun i=>μ i) e
  have hm : (Measure.pi μ') B'=(Measure.pi μ) B := by
    rw [←hpre]
    exact hmp.measure_preimage_emb E.measurableEmbedding B
  have hs : (∑ i,∫ x,(X' i x)^2 ∂(μ' i))=∑ i,∫ x,(X i x)^2 ∂(μ i) := e.sum_comp (fun i=>∫ x,(X i x)^2 ∂(μ i))
  rw [←hm,←hs]
  exact mid_signed_tail μ' X' ell L hell (fun i=>hX (e i))

end ChaosF.Proofs
