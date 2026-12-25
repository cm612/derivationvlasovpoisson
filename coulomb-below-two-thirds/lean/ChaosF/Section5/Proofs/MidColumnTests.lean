module
public import ChaosF.Section5.Proofs.MidColumnFibre

@[expose] public section
namespace ChaosF.Proofs
open Finset Set MeasureTheory Classical
open scoped ENNReal

theorem mid_positive_relative_tail_fintype {α : Type} [MeasurableSpace α] {ι : Type} [Fintype ι]
    (μ : ι→Measure α) [∀ i,IsProbabilityMeasure (μ i)]
    (X : ι→α→ℝ) (v t : ℝ) (hv : 0<v) (hX : ∀ i,Integrable (X i) (μ i) ∧ ∀ x,0≤X i x) :
    (Measure.pi μ) {Z | (∀ i,X i (Z i)≤v) ∧
      2*(∑ i,∫ x,X i x ∂(μ i))+t≤∑ i,X i (Z i)}≤ENNReal.ofReal (Real.exp (-t/v)) := by
  let e := (Fintype.equivFin ι).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι=>α) e
  let X' := fun i=>X (e i)
  let μ' := fun i=>μ (e i)
  letI : ∀ i,IsProbabilityMeasure (μ' i) := fun i=>inferInstanceAs (IsProbabilityMeasure (μ (e i)))
  let B := {Z : ι→α | (∀ i,X i (Z i)≤v) ∧ 2*(∑ i,∫ x,X i x ∂(μ i))+t≤∑ i,X i (Z i)}
  let B' := {Z : Fin (Fintype.card ι)→α | (∀ i,X' i (Z i)≤v) ∧ 2*(∑ i,∫ x,X' i x ∂(μ' i))+t≤∑ i,X' i (Z i)}
  have hpre : E ⁻¹' B=B' := by
    ext Z
    have hE (i : Fin (Fintype.card ι)) : E Z (e i)=Z i := by simp [E,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft]
    have hs : (∑ i,X i (E Z i))=∑ i,X' i (Z i) := by
      rw [←e.sum_comp (fun i=>X i (E Z i))]
      simp only [X',hE]
    have hm : (∑ i,∫ x,X i x ∂(μ i))=∑ i,∫ x,X' i x ∂(μ' i) := (e.sum_comp (fun i=>∫ x,X i x ∂(μ i))).symm
    change ((∀ i,X i (E Z i)≤v) ∧ 2*(∑ i,∫ x,X i x ∂(μ i))+t≤∑ i,X i (E Z i))↔
      ((∀ i,X' i (Z i)≤v) ∧ 2*(∑ i,∫ x,X' i x ∂(μ' i))+t≤∑ i,X' i (Z i))
    rw [hs,hm]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h i; simpa only [X',←hE i] using h (e i)
    · intro h i
      have hh := h (e.symm i)
      change X (e (e.symm i)) (Z (e.symm i))≤v at hh
      rw [e.apply_symm_apply] at hh
      simpa only [←hE (e.symm i),e.apply_symm_apply] using hh
  have hmp := measurePreserving_piCongrLeft (fun i=>μ i) e
  have hm : (Measure.pi μ') B'=(Measure.pi μ) B := by
    rw [←hpre]; exact hmp.measure_preimage_emb E.measurableEmbedding B
  rw [←hm]
  exact mid_positive_relative_tail μ' X' v t hv (fun i=>hX (e i))

/-- Signed fixed-colour test with the square-row variance and
sample-only cap, as in the manuscript. -/
theorem mid_column_signed {α : Type} [MeasurableSpace α] {N : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ]
    (F : (Fin N→α)→α→ℝ) (S : Finset (Fin N)) (c : Fin N→Bool)
    (Geom : Set (Fin N→α)) (hGeom : MeasurableSet Geom)
    (hF : Measurable (Function.uncurry F))
    (hcongr : ∀ w w', (∀ i,c i=true→w i=w' i)→∀ y,F w y=F w' y)
    (B V lam L : ℝ) (hB : 0≤B) (hlam : 0≤lam) (hlamB : lam*B≤1)
    (hcap : ∀ w∈Geom,∀ j∈S,c j=false→|F w (w j)|≤B)
    (hmean : ∀ w∈Geom,Integrable (F w) μ ∧ Integrable (fun y=>(F w y)^2) μ ∧
      (∫ y,F w y ∂μ)=0 ∧ (N:ℝ)*(∫ y,(F w y)^2 ∂μ)≤V) :
    (Measure.pi (fun _ : Fin N=>μ)) {w | w∈Geom ∧ L≤|midColumnTotal F S c w|}≤
      2*ENNReal.ofReal (Real.exp (2*lam^2*V-lam*L)) := by
  apply mid_column_fibre μ F S c Geom hGeom hF hcongr B {x | L≤|x|} (measurableSet_le measurable_const continuous_abs.measurable)
    _ hcap _ hB
  intro w hw ι hι J hJ hJc
  letI : Fintype ι := hι
  let X := fun j : ι=>fun y : α=>if J j∈S then F w y else 0
  obtain ⟨hFI,hFI₂,hFcz,hvar⟩ := hmean w hw
  have hX (j : ι) : Integrable (X j) μ ∧ Integrable (fun y=>(X j y)^2) μ ∧ (∫ y,X j y ∂μ)=0 := by
    by_cases hj : J j∈S
    · simpa [X,hj] using And.intro hFI (And.intro hFI₂ hFcz)
    · simp [X,hj]
  have hV0 : 0≤∫ y,(F w y)^2 ∂μ := integral_nonneg fun y=>sq_nonneg _
  have hvar' : (∑ j:ι,∫ y,(X j y)^2 ∂μ)≤V := by
    calc
      _ ≤ ∑ _j:ι,∫ y,(F w y)^2 ∂μ := sum_le_sum fun j _=>by by_cases hj : J j∈S <;> simp [X,hj,hV0]
      _ = (Fintype.card ι:ℝ)*(∫ y,(F w y)^2 ∂μ) := by simp
      _ ≤ (N:ℝ)*(∫ y,(F w y)^2 ∂μ) := mul_le_mul_of_nonneg_right (by exact_mod_cast (Fintype.card_le_of_injective J hJ).trans_eq (Fintype.card_fin N)) hV0
      _ ≤ _ := hvar
  have hsub : {x : ι→α | (∀ j,|X j (x j)|≤B) ∧ L≤|∑ j,X j (x j)|}⊆
      {x : ι→α | (∀ j,|lam*X j (x j)|≤1) ∧ L≤|∑ j,X j (x j)|} := by
    intro x hx; refine ⟨fun j=>?_,hx.2⟩
    rw [abs_mul,abs_of_nonneg hlam]
    exact (mul_le_mul_of_nonneg_left (hx.1 j) hlam).trans hlamB
  exact (measure_mono hsub).trans ((mid_signed_tail_fintype (fun _ : ι=>μ) X lam L hlam hX).trans
    (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hvar' (by positivity)) _))) (by positivity)))

/-- Positive relative-mean test on the same fixed fibre. This permits
a large deterministic mean, without paying it in the confidence
exponent or truncating the column law. -/
theorem mid_column_positive {α : Type} [MeasurableSpace α] {N : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ]
    (F : (Fin N→α)→α→ℝ) (S : Finset (Fin N)) (c : Fin N→Bool)
    (Geom : Set (Fin N→α)) (hGeom : MeasurableSet Geom)
    (hF : Measurable (Function.uncurry F))
    (hcongr : ∀ w w', (∀ i,c i=true→w i=w' i)→∀ y,F w y=F w' y)
    (B M t : ℝ) (hB : 0<B)
    (hcap : ∀ w∈Geom,∀ j∈S,c j=false→|F w (w j)|≤B)
    (hmean : ∀ w∈Geom,Integrable (F w) μ ∧ (∀ y,0≤F w y) ∧
      (N:ℝ)*(∫ y,F w y ∂μ)≤M) :
    (Measure.pi (fun _ : Fin N=>μ)) {w | w∈Geom ∧ 2*M+t≤midColumnTotal F S c w}≤
      ENNReal.ofReal (Real.exp (-t/B)) := by
  apply mid_column_fibre μ F S c Geom hGeom hF hcongr B {x | 2*M+t≤x} (measurableSet_le measurable_const measurable_id)
    _ hcap _ hB.le
  intro w hw ι hι J hJ hJc
  letI : Fintype ι := hι
  let X := fun j : ι=>fun y : α=>if J j∈S then F w y else 0
  obtain ⟨hFI,hF0,hm⟩ := hmean w hw
  have hX (j : ι) : Integrable (X j) μ ∧ ∀ y,0≤X j y := by
    by_cases hj : J j∈S
    · simpa [X,hj] using And.intro hFI hF0
    · simp [X,hj]
  have hM0 : 0≤∫ y,F w y ∂μ := integral_nonneg hF0
  have hm' : (∑ j:ι,∫ y,X j y ∂μ)≤M := by
    calc
      _ ≤ ∑ _j:ι,∫ y,F w y ∂μ := sum_le_sum fun j _=>by by_cases hj : J j∈S <;> simp [X,hj,hM0]
      _ = (Fintype.card ι:ℝ)*(∫ y,F w y ∂μ) := by simp
      _ ≤ (N:ℝ)*(∫ y,F w y ∂μ) := mul_le_mul_of_nonneg_right (by exact_mod_cast (Fintype.card_le_of_injective J hJ).trans_eq (Fintype.card_fin N)) hM0
      _ ≤ _ := hm
  have hsub : {x : ι→α | (∀ j,|X j (x j)|≤B) ∧ 2*M+t≤∑ j,X j (x j)}⊆
      {x : ι→α | (∀ j,X j (x j)≤B) ∧ 2*(∑ j,∫ y,X j y ∂μ)+t≤∑ j,X j (x j)} := by
    intro x hx
    exact ⟨fun j=>(le_abs_self _).trans (hx.1 j),(by linarith only [hm',hx.2])⟩
  exact (measure_mono hsub).trans (mid_positive_relative_tail_fintype (fun _ : ι=>μ) X B t hB hX)

end ChaosF.Proofs
