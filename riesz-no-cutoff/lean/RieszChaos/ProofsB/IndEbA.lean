module

public import RieszChaos.ProofsB.IndA2

@[expose] public section

/-!
# IND-E(b-d) helpers: Fubini on `Fin 3 → X` and a Schur-type product bound (`IndEbA`)

* `indeb_fin3_lintegral`: iterated lintegral over the product measure `μ^{⊗3}`.
* `indeb_fin3_prod_bound`: `∫⁻ A(W0,W1) B(W0,W2) dμ^{⊗3} ≤ a b` when the row integrals of
  `A` (in the second variable) are `≤ a` and those of `B` (in the third) are `≤ b`.
-/

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

/-- Iterated lintegral over the product measure on `Fin 3 → X`. -/
theorem indeb_fin3_lintegral (μ : Measure X) [IsProbabilityMeasure μ] (G : X → X → X → ℝ≥0∞)
    (hG : Measurable (fun p : X × X × X => G p.1 p.2.1 p.2.2)) :
    ∫⁻ W : Fin 3 → X, G (W 0) (W 1) (W 2) ∂(Measure.pi fun _ : Fin 3 => μ)
      = ∫⁻ x, ∫⁻ y, ∫⁻ z, G x y z ∂μ ∂μ ∂μ := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0
  have hF : Measurable (fun q : X × (Fin 2 → X) => G q.1 (q.2 0) (q.2 1)) :=
    hG.comp ((measurable_fst (α := X) (β := Fin 2 → X)).prodMk
      ((((measurable_pi_apply (0 : Fin 2)).comp (measurable_snd (α := X) (β := Fin 2 → X))).prodMk
        (((measurable_pi_apply (1 : Fin 2)).comp (measurable_snd (α := X) (β := Fin 2 → X)))))))
  have key : ∀ W : Fin 3 → X, G (W 0) (W 1) (W 2) =
      (fun q : X × (Fin 2 → X) => G q.1 (q.2 0) (q.2 1))
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => X) 0 W) := fun W => rfl
  have h2 : ∀ x : X, ∫⁻ y', G x (y' 0) (y' 1) ∂(Measure.pi fun _ : Fin 2 => μ)
      = ∫⁻ y, ∫⁻ z, G x y z ∂μ ∂μ := by
    intro x
    have hm2 := measurePreserving_finTwoArrow μ
    have hH : Measurable (fun p : X × X => G x p.1 p.2) :=
      hG.comp (measurable_const.prodMk measurable_id)
    have e : ∫⁻ a, (fun p : X × X => G x p.1 p.2) (MeasurableEquiv.finTwoArrow a)
        ∂(Measure.pi fun _ : Fin 2 => μ) = ∫⁻ p, G x p.1 p.2 ∂(μ.prod μ) :=
      hm2.lintegral_comp hH
    have e' : ∫⁻ y', G x (y' 0) (y' 1) ∂(Measure.pi fun _ : Fin 2 => μ)
        = ∫⁻ p, G x p.1 p.2 ∂(μ.prod μ) := e
    rw [e', lintegral_prod _ (hH.aemeasurable)]
  calc ∫⁻ W : Fin 3 → X, G (W 0) (W 1) (W 2) ∂(Measure.pi fun _ : Fin 3 => μ)
      = ∫⁻ W : Fin 3 → X, (fun q : X × (Fin 2 → X) => G q.1 (q.2 0) (q.2 1))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => X) 0 W)
          ∂(Measure.pi fun _ : Fin 3 => μ) := by
        simp only [← key]
    _ = ∫⁻ q, G q.1 (q.2 0) (q.2 1) ∂(μ.prod (Measure.pi fun _ : Fin 2 => μ)) := by
        exact hmp.lintegral_comp hF
    _ = ∫⁻ x, ∫⁻ y', G x (y' 0) (y' 1) ∂(Measure.pi fun _ : Fin 2 => μ) ∂μ :=
        lintegral_prod _ hF.aemeasurable
    _ = ∫⁻ x, ∫⁻ y, ∫⁻ z, G x y z ∂μ ∂μ ∂μ := by
        congr 1; funext x; exact h2 x

/-- A Schur-type bound: row integrals `≤ a` and column integrals `≤ b` give `∫⁻ A B ≤ a b`. -/
theorem indeb_fin3_prod_bound (μ : Measure X) [IsProbabilityMeasure μ]
    (A B : X → X → ℝ≥0∞) (hA : Measurable (Function.uncurry A))
    (hB : Measurable (Function.uncurry B)) (a b : ℝ≥0∞)
    (ha : ∀ x, ∫⁻ y, A x y ∂μ ≤ a) (hb : ∀ x, ∫⁻ z, B x z ∂μ ≤ b) :
    ∫⁻ W : Fin 3 → X, A (W 0) (W 1) * B (W 0) (W 2) ∂(Measure.pi fun _ : Fin 3 => μ) ≤ a * b := by
  have hmeas : Measurable (fun p : X × X × X => A p.1 p.2.1 * B p.1 p.2.2) :=
    ((hA.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hB.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  rw [indeb_fin3_lintegral μ (fun x y z => A x y * B x z) hmeas]
  have hBz : ∀ x, Measurable (fun z => B x z) := fun x =>
    hB.comp (measurable_const.prodMk measurable_id)
  have hAy : ∀ x, Measurable (fun y => A x y) := fun x =>
    hA.comp (measurable_const.prodMk measurable_id)
  calc ∫⁻ x, ∫⁻ y, ∫⁻ z, A x y * B x z ∂μ ∂μ ∂μ
      = ∫⁻ x, (∫⁻ y, A x y ∂μ) * (∫⁻ z, B x z ∂μ) ∂μ := by
        refine lintegral_congr fun x => ?_
        simp only [lintegral_const_mul _ (hBz x)]
        rw [lintegral_mul_const _ (hAy x)]
    _ ≤ ∫⁻ _x, a * b ∂μ := lintegral_mono fun x => mul_le_mul' (ha x) (hb x)
    _ = a * b := by simp

end RieszChaos.ProofsB
