module
public import ChaosF.Section5.Proofs.FutureTupleThree
public import ChaosF.Section5.Proofs.FutureMixedRows

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set

/-- Conditional moment data for the visit/matrix energy. All constants
are real and nonnegative, with no independence assumed on a repeated
edge. -/
structure FutureMatrixData {α : Type} [MeasurableSpace α] (μ : Measure α)
    (J B : α→α→ℝ) (M j₀ b₁ b₂ m₁ m₂ : ℝ) : Prop where
  Mpos : 0≤M
  jpos : 0≤j₀
  b₁pos : 0≤b₁
  b₂pos : 0≤b₂
  m₁pos : 0≤m₁
  m₂pos : 0≤m₂
  Jmeas : Measurable (Function.uncurry J)
  Bmeas : Measurable (Function.uncurry B)
  Jsym : ∀ x y,J x y=J y x
  Bsym : ∀ x y,B x y=B y x
  Jbound : ∀ x y,0≤J x y ∧ J x y≤1
  Bbound : ∀ x y,0≤B x y ∧ B x y≤M
  Jmean : ∀ x,∫ y,J x y ∂μ≤j₀
  Bmean : ∀ x,∫ y,B x y ∂μ≤b₁
  Bsecond : ∀ x,∫ y,(B x y)^2 ∂μ≤b₂
  mixed₁ : ∀ x,∫ y,J x y*B x y ∂μ≤m₁
  mixed₂ : ∀ x,∫ y,J x y*(B x y)^2 ∂μ≤m₂

namespace FutureMatrixData
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {J B : α→α→ℝ} {M j₀ b₁ b₂ m₁ m₂ : ℝ}
variable (h : FutureMatrixData μ J B M j₀ b₁ b₂ m₁ m₂)
include h

theorem JBmeas : Measurable (Function.uncurry (fun x y=>J x y*B x y)) := h.Jmeas.mul h.Bmeas
theorem BBmeas : Measurable (Function.uncurry (fun x y=>(B x y)^2)) := h.Bmeas.pow_const 2
theorem JBBmeas : Measurable (Function.uncurry (fun x y=>J x y*(B x y)^2)) := h.Jmeas.mul h.BBmeas
theorem JBbound (x y : α) : 0≤J x y*B x y ∧ J x y*B x y≤M :=
    ⟨mul_nonneg (h.Jbound _ _).1 (h.Bbound _ _).1,
      (mul_le_of_le_one_left (h.Bbound _ _).1 (h.Jbound _ _).2).trans (h.Bbound _ _).2⟩
theorem BBbound (x y : α) : 0≤B x y^2 ∧ B x y^2≤M^2 :=
    ⟨sq_nonneg _,pow_le_pow_left₀ (h.Bbound _ _).1 (h.Bbound _ _).2 _⟩
theorem JBBbound (x y : α) : 0≤J x y*B x y^2 ∧ J x y*B x y^2≤M^2 :=
    ⟨mul_nonneg (h.Jbound _ _).1 (sq_nonneg _),(mul_le_of_le_one_left (sq_nonneg _) (h.Jbound _ _).2).trans (h.BBbound _ _).2⟩

/-- Repeated visit edge twice. -/
theorem two_labels {N : ℕ} (i j : Fin N) (hij : i≠j) :
    (∫ Z,J (Z i) (Z j)*(B (Z i) (Z j))^2 ∂Measure.pi (fun _ : Fin N=>μ))≤m₂ :=
  future_tuple_pair μ i j hij (fun x y=>J x y*B x y^2) (M^2) m₂ (sq_nonneg _) h.m₂pos h.JBBmeas h.JBBbound h.mixed₂

/-- One repeated visit edge and one other edge. -/
theorem three_labels_mixed {N : ℕ} (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∫ Z,J (Z i) (Z j)*B (Z i) (Z j)*B (Z i) (Z k) ∂Measure.pi (fun _ : Fin N=>μ))≤m₁*b₁ :=
  future_tuple_two μ i j k hij hik hjk (fun x y=>J x y*B x y) B M M m₁ b₁
    h.Mpos h.Mpos h.m₁pos h.b₁pos h.JBmeas h.Bmeas h.JBbound h.Bbound h.mixed₁ h.Bmean

/-- The matrix edge occurs twice and is distinct from the visit edge. -/
theorem three_labels_square {N : ℕ} (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∫ Z,J (Z i) (Z j)*B (Z i) (Z k)^2 ∂Measure.pi (fun _ : Fin N=>μ))≤j₀*b₂ :=
  future_tuple_two μ i j k hij hik hjk J (fun x y=>B x y^2) 1 (M^2) j₀ b₂
    zero_le_one (sq_nonneg _) h.jpos h.b₂pos h.Jmeas h.BBmeas h.Jbound h.BBbound h.Jmean h.Bsecond

/-- A triangle, controlled by the same three-label square scale. -/
theorem three_labels_cycle {N : ℕ} (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∫ Z,J (Z i) (Z j)*B (Z i) (Z k)*B (Z j) (Z k) ∂Measure.pi (fun _ : Fin N=>μ))≤j₀*b₂ :=
  future_tuple_triangle μ i j k hij hik hjk J B 1 M j₀ b₂ zero_le_one h.Mpos h.jpos h.b₂pos
    h.Jmeas h.Bmeas h.Jbound h.Bbound h.Jmean h.Bsecond

/-- Four distinct labels form a tree. -/
theorem four_labels {N : ℕ} (i j k l p : Fin N) (hij : i≠j) (hik : i≠k) (hil : i≠l)
    (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) (hp : p=i ∨ p=k) :
    (∫ Z,J (Z i) (Z j)*B (Z i) (Z k)*B (Z p) (Z l) ∂Measure.pi (fun _ : Fin N=>μ))≤j₀*b₁*b₁ :=
  future_tuple_three μ i j k l p hij hik hil hjk hjl hkl hp J B B 1 M M j₀ b₁ b₁
    zero_le_one h.Mpos h.Mpos h.jpos h.b₁pos h.b₁pos h.Jmeas h.Bmeas h.Bmeas h.Jbound h.Bbound h.Bbound h.Jmean h.Bmean h.Bmean
end FutureMatrixData
end ChaosF.Proofs
