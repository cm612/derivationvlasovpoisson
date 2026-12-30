module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

universe u

variable {X : Type u} [MeasurableSpace X]

/-- Bounded measurable real functions are integrable on a probability space. -/
lemma clt_integrable_bdd {ν : Measure X} [IsProbabilityMeasure ν] {g : X → ℝ}
    (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) : Integrable g ν :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

/-- Coordinate integration: integrating a bounded measurable function over the
product law equals integrating, over the coordinate `k`, the one-coordinate average. -/
lemma clt_coord_eq {n : ℕ} {μ : Measure X} [IsProbabilityMeasure μ] (k : Fin (n + 1))
    (F : (Fin (n + 1) → X) → ℝ) (hF : Measurable F) {C : ℝ} (hC : ∀ Z, |F Z| ≤ C) :
    ∫ Z, F Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ Z, (∫ x, F (Function.update Z k x) ∂μ) ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  set P := Measure.pi fun _ : Fin (n + 1) => μ with hP
  set Q := Measure.pi fun _ : Fin n => μ with hQ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) k
  have hmp : MeasurePreserving e P (μ.prod Q) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) k
  -- the fibre average, as a function of the remaining coordinates
  let c : (Fin n → X) → ℝ := fun rest => ∫ x, F (Fin.insertNth (α := fun _ : Fin (n + 1) => X) k x rest) ∂μ
  have hsymm : ∀ p : X × (Fin n → X),
      e.symm p = Fin.insertNth (α := fun _ : Fin (n + 1) => X) k p.1 p.2 := fun p => rfl
  -- the left side
  have hL : ∫ Z, F Z ∂P = ∫ rest, c rest ∂Q := by
    have h1 := hmp.integral_comp' (fun p => F (e.symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at h1
    rw [h1, integral_prod_symm]
    · rfl
    · exact clt_integrable_bdd (hF.comp e.symm.measurable) (C := C) (fun p => hC _)
  -- the right side
  have hR : ∫ Z, (∫ x, F (Function.update Z k x) ∂μ) ∂P = ∫ rest, c rest ∂Q := by
    let G : (Fin (n + 1) → X) → ℝ := fun Z => ∫ x, F (Function.update Z k x) ∂μ
    have h1 := hmp.integral_comp' (fun p => G (e.symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at h1
    rw [h1]
    have hGc : ∀ p : X × (Fin n → X), G (e.symm p) = c p.2 := by
      intro p
      simp only [G, c, hsymm, Fin.update_insertNth]
    simp only [hGc]
    rw [integral_fun_snd]
    simp
  rw [hL, hR]

/-- If `B` is invariant under changing coordinate `k` and the one-coordinate
average of `A` vanishes, then `∫ A B = 0`. -/
lemma clt_zero_of_coord {n : ℕ} {μ : Measure X} [IsProbabilityMeasure μ] (k : Fin (n + 1))
    {A B : (Fin (n + 1) → X) → ℝ} (hA : Measurable A) (hB : Measurable B)
    {CA CB : ℝ} (hCA : ∀ Z, |A Z| ≤ CA) (hCB : ∀ Z, |B Z| ≤ CB)
    (hBk : ∀ Z x, B (Function.update Z k x) = B Z)
    (hAk : ∀ Z, ∫ x, A (Function.update Z k x) ∂μ = 0) :
    ∫ Z, A Z * B Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) = 0 := by
  have hbd : ∀ Z, |A Z * B Z| ≤ CA * CB := fun Z => by
    rw [abs_mul]
    exact mul_le_mul (hCA Z) (hCB Z) (abs_nonneg _) ((abs_nonneg _).trans (hCA Z))
  rw [clt_coord_eq k (fun Z => A Z * B Z) (hA.mul hB) hbd]
  have : ∀ Z, ∫ x, A (Function.update Z k x) * B (Function.update Z k x) ∂μ = 0 := by
    intro Z
    simp only [hBk]
    rw [integral_mul_const, hAk Z, zero_mul]
  simp [this]

/-- Product lemma: if `A` is invariant under changing coordinate `k`, then
`∫ A(Z) g(Z k) = (∫ g) (∫ A)`. -/
lemma clt_prod_coord {n : ℕ} {μ : Measure X} [IsProbabilityMeasure μ] (k : Fin (n + 1))
    {A : (Fin (n + 1) → X) → ℝ} (hA : Measurable A) {CA : ℝ} (hCA : ∀ Z, |A Z| ≤ CA)
    {g : X → ℝ} (hg : Measurable g) {Cg : ℝ} (hCg : ∀ x, |g x| ≤ Cg)
    (hAk : ∀ Z x, A (Function.update Z k x) = A Z) :
    ∫ Z, A Z * g (Z k) ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      (∫ x, g x ∂μ) * ∫ Z, A Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  have hbd : ∀ Z, |A Z * g (Z k)| ≤ CA * Cg := fun Z => by
    rw [abs_mul]
    exact mul_le_mul (hCA Z) (hCg _) (abs_nonneg _) ((abs_nonneg _).trans (hCA Z))
  rw [clt_coord_eq k (fun Z => A Z * g (Z k)) (hA.mul (hg.comp (measurable_pi_apply k))) hbd]
  have : ∀ Z, ∫ x, A (Function.update Z k x) * g (Function.update Z k x k) ∂μ =
      A Z * ∫ x, g x ∂μ := by
    intro Z
    simp only [hAk, Function.update_self]
    rw [integral_const_mul]
  simp only [this]
  rw [integral_mul_const, mul_comm]

end RieszChaos.ProofsB
