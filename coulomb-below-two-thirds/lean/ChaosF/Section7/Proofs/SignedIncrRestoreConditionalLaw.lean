module

public import ChaosF.Section7.Proofs.SignedIncrRestoreUpdateLaw

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Replace the one variable in the conditional integral by a
finite product whose other pair laws are Dirac factors. -/
theorem signed_restore_conditional_law {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] (μ ν : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (ω : ι → X × X) (e : ι) (G : (ι → X × X) → ℝ) (hG : Measurable G) (B : ℝ)
    (hb : ∀ μ' ν' : ι → Measure X, ∀ [∀ i, IsProbabilityMeasure (μ' i)]
      [∀ i, IsProbabilityMeasure (ν' i)], μ' e=μ e →
      (∫ ω',G ω' ∂(Measure.pi fun i => (μ' i).prod (ν' i))) ≤ B) :
    (∫ x,G (Function.update ω e x) ∂((μ e).prod (ν e))) ≤ B := by
  let μ' (d : ι) := if d=e then μ d else Measure.dirac (ω d).1
  let ν' (d : ι) := if d=e then ν d else Measure.dirac (ω d).2
  letI : ∀ d, IsProbabilityMeasure (μ' d) := fun d => by
    by_cases hd : d=e <;> simp only [μ',hd,ite_true,ite_false] <;> infer_instance
  letI : ∀ d, IsProbabilityMeasure (ν' d) := fun d => by
    by_cases hd : d=e <;> simp only [ν',hd,ite_true,ite_false] <;> infer_instance
  have hlaw : (Measure.pi fun i => (μ' i).prod (ν' i)) =
      (Measure.pi fun i => if i=e then (μ e).prod (ν e) else Measure.dirac (ω i)) := by
    congr 1
    funext i
    by_cases hi : i=e
    · subst i
      simp [μ',ν']
    · simp only [μ',ν',if_neg hi]
      exact Measure.dirac_prod_dirac
  have hbound := hb μ' ν' (by simp [μ'])
  rw [hlaw] at hbound
  have hpres := signed_restore_update_law ω e ((μ e).prod (ν e))
  have hh := integral_map (μ := (μ e).prod (ν e)) hpres.measurable.aemeasurable hG.aestronglyMeasurable
  rw [hpres.map_eq] at hh
  rw [←hh]
  exact hbound

end ChaosF.S7
