module
public import ThermalChaos.Infra.OneSided.Partition.Large
public import ThermalChaos.Infra.OneSided.ExponentialFinal
public import ThermalChaos.Infra.OneSided.EntropyProxy
public import ThermalChaos.Infra.OneSided.Entropy
public import ThermalChaos.Infra.OneSided.Proxy
public import ThermalChaos.Infra.OneSided.Expectation
public import ThermalChaos.Infra.OneSidedDefs
public import ThermalChaos.Infra.OneSided.Martingale
public import ThermalChaos.Infra.Green

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

universe u

/-- P1: the exact scalar inequality and convex differentiable remainder. -/
theorem psi_facts (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ConvexOn ℝ univ psi ∧ ContDiff ℝ (⊤ : ℕ∞) psi ∧
    (∀ x, 0 ≤ psi x ∧ psi x ≤ |x| ∧ psi x ≤ x^2/2) ∧
    (∀ x, (1+|x|)*|deriv psi x|^2 ≤ 6*psi x) ∧
    ∀ x, (if x ≤ Λ then Real.exp x else 0) ≤
      1+x+(4*Real.exp Λ)*psi x :=
  OneSidedProofs.psi_facts_proof Λ hΛ

/-- P1: degeneracy and bounds after double centring. -/
theorem centered_facts {α : Type u} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ)
    (hh : KernelData ν h b v) :
    Measurable (Function.uncurry (centered ν h)) ∧
    (∀ x y, centered ν h x y = centered ν h y x ∧ -2*b ≤ centered ν h x y) ∧
    (∀ x, Integrable (centered ν h x) ν ∧ (∫ y, centered ν h x y ∂ν)=0 ∧
      (∫ y, |centered ν h x y| ∂ν) ≤ 4*b) ∧
    (∫ x, ∫ y, (centered ν h x y)^2 ∂ν ∂ν) ≤ 16*v :=
  OneSidedProofs.centered_facts_proof ν h b v hh

/-- P1: sequential conditioning for the restricted exponential. Nonnegative
integral avoids a default value if integrability has not yet been proved. -/
theorem restricted_martingale {α : Type u} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v)
    (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam Λ : ℝ) (hΛ : 1 ≤ Λ) :
    MeasurableSet (restrictedEvent ν h N lam Λ n) ∧
    (∫⁻ X in restrictedEvent ν h N lam Λ n,
      ENNReal.ofReal (Real.exp (2*lam*Bkernel ν h N X -
        (4*Real.exp Λ)*remainder ν h N lam X)) ∂(Measure.pi fun _ : Fin n => ν)) ≤ 1 :=
  OneSidedProofs.restricted_martingale_proof ν h b v hh N n hN hn lam Λ hΛ

/-- P2: bounded remainder and quadratic mean, from degeneracy of independent rows. -/
theorem remainder_expectation {α : Type u} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v)
    (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam : ℝ) :
    Measurable (remainder ν h N lam (n := n)) ∧
    (∀ X : Fin n → α, 0 ≤ remainder ν h N lam X ∧
      remainder ν h N lam X ≤ 8*(n:ℝ)*|lam| *b) ∧
    Integrable (remainder ν h N lam (n := n)) (Measure.pi fun _ : Fin n => ν) ∧
    (∫ X, remainder ν h N lam X ∂(Measure.pi fun _ : Fin n => ν)) ≤ 32*lam^2*v :=
  OneSidedProofs.remainder_expectation_proof ν h b v hh N n hN hn lam

/-- P3: one-sided self-bounding proxy from convexity and the row mean b. -/
theorem remainder_proxy :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (ν : Measure α)
      [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ),
      KernelData ν h b v → ∀ N n : ℕ, 1 ≤ N → n ≤ N → ∀ lam : ℝ, |lam| *b ≤ 1 →
      ∀ X : Fin n → α,
        replacementProxy ν (remainder ν h N lam) X ≤ C*|lam| *b*remainder ν h N lam X :=
  OneSidedProofs.remainder_proxy_proof

/-- P4: entropy tensorisation proved by elementary conditional Jensen.
Bounded positive Y with uniform positive lower bound makes every integral genuine;
the only application is Y=exp(sF), F nonnegative bounded. -/
theorem entropy_tensorisation {α : Type u} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (Y : (Fin n → α) → ℝ) (hYm : Measurable Y)
    (a A : ℝ) (ha : 0 < a) (hY : ∀ X, a ≤ Y X ∧ Y X ≤ A) :
    entropyFunctional (Measure.pi fun _ : Fin n => ν) Y ≤
      ∑ i, ∫ X, entropyFunctional ν (fun y => Y (Function.update X i y))
        ∂(Measure.pi fun _ : Fin n => ν) :=
  OneSidedProofs.entropy_tensorisation_proof ν n Y hYm a A ha hY

/-- P4: one-sided conditional covariance bound. -/
theorem entropy_proxy {α : Type u} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (F : (Fin n → α) → ℝ) (hFm : Measurable F) (M : ℝ)
    (hF : ∀ X, 0 ≤ F X ∧ F X ≤ M) (s : ℝ) (hs : 0 < s) :
    entropyFunctional (Measure.pi fun _ : Fin n => ν) (fun X => Real.exp (s*F X)) ≤
      s^2 * (∫ X, Real.exp (s*F X)*replacementProxy ν F X
        ∂(Measure.pi fun _ : Fin n => ν)) :=
  OneSidedProofs.entropy_proxy_proof ν n F hFm M hF s hs

/-- P4: Herbst-type bound from a bounded self-bounding replacement proxy.
The constants are explicit; no entropy inequality assumed. -/
theorem selfBounding_exponential {α : Type u} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (F : (Fin n → α) → ℝ) (hFm : Measurable F) (M c A : ℝ)
    (hc : 0 ≤ c) (hA : 0 < A) (hsmall : c*A ≤ 1/2)
    (hF : ∀ X, 0 ≤ F X ∧ F X ≤ M)
    (hproxy : ∀ X, replacementProxy ν F X ≤ c*F X) :
    Real.log (∫ X, Real.exp (A*F X) ∂(Measure.pi fun _ : Fin n => ν)) ≤
      2*A*(∫ X, F X ∂(Measure.pi fun _ : Fin n => ν)) :=
  OneSidedProofs.selfBounding_exponential_proof ν n F hFm M c A hc hA hsmall hF hproxy

/-- P4: eq:one approved expectation form, uniform n≤N, lam of either sign.
The restricted integral is finite by the bound. -/
theorem one_sided_exponential (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 4*c ≤ 1 ∧
      ∀ (α : Type u) [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
      (h : α → α → ℝ) (b v : ℝ), KernelData ν h b v →
      ∀ N n : ℕ, 1 ≤ N → n ≤ N → ∀ lam : ℝ, |lam| *b ≤ c →
      (∫⁻ X in restrictedEvent ν h N lam Λ n,
        ENNReal.ofReal (Real.exp (lam*Bkernel ν h N X)) ∂(Measure.pi fun _ : Fin n => ν)) ≤
          ENNReal.ofReal (Real.exp (C*lam^2*v)) :=
  OneSidedProofs.one_sided_exponential_proof Λ hΛ

/-- P1/P5: the negative-sign restriction disappears when 4|lam|b≤1. -/
theorem negative_restriction {α : Type u} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (h : α → α → ℝ) (b v : ℝ) (hh : KernelData ν h b v)
    (N n : ℕ) (hN : 1 ≤ N) (hn : n ≤ N) (lam Λ : ℝ)
    (hlam : lam ≤ 0) (hΛ : 1 ≤ Λ) (hsmall : 4*|lam| *b ≤ 1) :
    restrictedEvent ν h N lam Λ n = univ :=
  OneSidedProofs.negative_restriction_proof ν h b v hh N n hN hn lam Λ hlam hΛ hsmall

/-- P5: partition proposition for arbitrary bounded density. Real Bochner
integrability explicit before log so no default integral can satisfy conclusion. -/
theorem partition_estimate (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → ∀ s : ℝ, 0 ≤ s →
        Integrable (fun X : Fin N → Position g => Real.exp (-s*BG g ρ X))
          (Measure.pi fun _ => mu g ρ) ∧
        1 ≤ (∫ X : Fin N → Position g, Real.exp (-s*BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ∧
        Real.log (∫ X : Fin N → Position g, Real.exp (-s*BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ≤
          C*min (s^2) (s^(3/2 : ℝ)) :=
  OneSidedProofs.partition_estimate_of g hg Cρ hCρ (green_split g hg Cρ hCρ) (smooth_B_lower g hg Cρ hCρ)

end ThermalChaos
