module
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal

/-- The centre of a root test may be a sampled mark, provided the
tested terms exclude that mark. Integrating a dummy independent
coordinate avoids any measurable choice of the conditional good sets. -/
theorem current_sampled_root_event {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ} (i : Fin N)
    (E : Set (α×(Fin N→α))) (hE : MeasurableSet E)
    (he : ∀ x Z z,(x,Function.update Z i z)∈E ↔ (x,Z)∈E)
    (ε : ℝ≥0∞) (hprob : ∀ x,(Measure.pi fun _ : Fin N=>μ) {Z | (x,Z)∈E}≤ε) :
    (Measure.pi fun _ : Fin N=>μ) {Z | (Z i,Z)∈E}≤ε := by
  let ν := Measure.pi fun _ : Fin N=>μ
  let K := E.indicator (1 : (α×(Fin N→α))→ℝ≥0∞)
  have hK : Measurable K := measurable_const.indicator hE
  let f := fun Z : Fin N→α=>K (Z i,Z)
  let g := fun Z : Fin N→α=>∫⁻ x,K (x,Z) ∂μ
  have hf : Measurable f := hK.comp ((measurable_pi_apply i).prodMk measurable_id)
  have hg : Measurable g := hK.lintegral_prod_left'
  have hdep (x : α) (Z : Fin N→α) (z : α) : K (x,Function.update Z i z)=K (x,Z) := by
    unfold K
    by_cases hx : (x,Z)∈E
    · simp [hx,(he x Z z).2 hx]
    · simp [hx,show (x,Function.update Z i z)∉E from fun hp=>hx ((he x Z z).1 hp)]
  have hfg : ∫⁻ Z,f Z ∂ν=∫⁻ Z,g Z ∂ν := by
    apply lintegral_eq_of_lmarginal_eq ({i}:Finset (Fin N)) hf hg
    rw [lmarginal_singleton,lmarginal_singleton]
    funext Z
    have h1 (x : α) : f (Function.update Z i x)=K (x,Z) := by
      unfold f
      rw [Function.update_self,hdep]
    have h2 (x : α) : g (Function.update Z i x)=g Z := by
      unfold g
      simp_rw [hdep]
    simp_rw [h1,h2,lintegral_const,measure_univ,mul_one]
    rfl
  have hD : MeasurableSet {Z : Fin N→α | (Z i,Z)∈E} :=
    ((measurable_pi_apply i).prodMk measurable_id) hE
  have hEq : (∫⁻ Z,f Z ∂ν)=ν {Z | (Z i,Z)∈E} := by
    have heq : f=({Z : Fin N→α | (Z i,Z)∈E} : Set (Fin N→α)).indicator 1 := by
      funext Z
      by_cases hx : (Z i,Z)∈E <;> simp [f,K,hx]
    rw [heq,lintegral_indicator_one hD]
  rw [←hEq,hfg]
  unfold g
  rw [←lintegral_lintegral_swap (f:=fun x Z=>K (x,Z)) (μ:=μ) (ν:=ν) hK.aemeasurable]
  calc
    _ ≤ ∫⁻ _x,ε ∂μ := by
      apply lintegral_mono
      intro x
      have hS : MeasurableSet {Z : Fin N→α | (x,Z)∈E} := (measurable_const.prodMk measurable_id) hE
      have heq : (fun Z : Fin N→α=>K (x,Z))=({Z : Fin N→α | (x,Z)∈E} : Set (Fin N→α)).indicator 1 := by
        funext Z
        by_cases hx : (x,Z)∈E <;> simp [K,hx]
      change (∫⁻ Z,K (x,Z) ∂ν)≤ε
      rw [heq,lintegral_indicator_one hS]
      exact hprob x
    _ = ε := by simp

end ChaosF.Proofs
