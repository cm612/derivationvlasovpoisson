module
public import ThermalChaos.Infra.OneSided.Exponential
public import ThermalChaos.Infra.OneSided.Herbst

/-! The one-sided exponential estimate, with the Herbst step `selfBounding_exponential_proof` inserted. -/

@[expose] public section

open MeasureTheory

universe u

namespace ThermalChaos.OneSidedProofs

theorem one_sided_exponential_proof (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 4*c ≤ 1 ∧
      ∀ (α : Type u) [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
      (h : α → α → ℝ) (b v : ℝ), KernelData ν h b v →
      ∀ N n : ℕ, 1 ≤ N → n ≤ N → ∀ lam : ℝ, |lam| *b ≤ c →
      (∫⁻ X in restrictedEvent ν h N lam Λ n,
        ENNReal.ofReal (Real.exp (lam*Bkernel ν h N X)) ∂(Measure.pi fun _ : Fin n => ν)) ≤
          ENNReal.ofReal (Real.exp (C*lam^2*v)) :=
  one_sided_exponential_of
    (fun μ _ n F hFm M c A hc hA hs hF hp => selfBounding_exponential_proof μ n F hFm M c A hc hA hs hF hp) Λ hΛ

end ThermalChaos.OneSidedProofs
