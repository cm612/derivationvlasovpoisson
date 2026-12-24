module
public import ThermalChaos.Infra.GreenDefs

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

universe u

/-- P1: all row bounds finite, with mean b and second moment v uniform in mark.
No assumption that h itself is uniformly bounded. -/
structure KernelData {α : Type u} [MeasurableSpace α] (ν : Measure α)
    (h : α → α → ℝ) (b v : ℝ) : Prop where
  b_nonneg : 0 ≤ b
  v_nonneg : 0 ≤ v
  measurable : Measurable (Function.uncurry h)
  symmetric : ∀ x y, h x y=h y x
  nonneg : ∀ x y, 0 ≤ h x y
  rowInt : ∀ x, Integrable (h x) ν
  rowSqInt : ∀ x, Integrable (fun y => (h x y)^2) ν
  rowBound : ∀ x, rowMean ν h x ≤ b
  rowSqBound : ∀ x, (∫ y, (h x y)^2 ∂ν) ≤ v

noncomputable def psi (x : ℝ) : ℝ := Real.sqrt (1+x^2)-1

noncomputable def zStep {α : Type u} [MeasurableSpace α] (ν : Measure α)
    (h : α → α → ℝ) (N : ℕ) (lam : ℝ) {n : ℕ} (X : Fin n → α)
    (m : Fin n) (y : α) : ℝ :=
  2*lam*q N * ∑ i ∈ Finset.Iio m, centered ν h (X i) y

def restrictedEvent {α : Type u} [MeasurableSpace α] (ν : Measure α)
    (h : α → α → ℝ) (N : ℕ) (lam Λ : ℝ) (n : ℕ) : Set (Fin n → α) :=
  {X | ∀ m, zStep ν h N lam X m (X m) ≤ Λ}

noncomputable def remainder {α : Type u} [MeasurableSpace α] (ν : Measure α)
    (h : α → α → ℝ) (N : ℕ) (lam : ℝ) {n : ℕ} (X : Fin n → α) : ℝ :=
  ∑ m, ∫ y, psi (zStep ν h N lam X m y) ∂ν

noncomputable def replacementProxy {α : Type u} [MeasurableSpace α] (ν : Measure α)
    {n : ℕ} (F : (Fin n → α) → ℝ) (X : Fin n → α) : ℝ :=
  ∑ i, ∫ y, (max (F X - F (Function.update X i y)) 0)^2 ∂ν

noncomputable def entropyFunctional {α : Type u} [MeasurableSpace α]
    (P : Measure α) (Y : α → ℝ) : ℝ :=
  (∫ x, Y x * Real.log (Y x) ∂P) -
    (∫ x, Y x ∂P) * Real.log (∫ x, Y x ∂P)

end ThermalChaos
