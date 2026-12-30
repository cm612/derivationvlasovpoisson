module

public import RieszChaos.ProofsB.IndBPair
public import RieszChaos.ProofsB.IndAPi
public import RieszChaos.ProofsB.IndA0

@[expose] public section

/-!
# Marginals of the product law for the bounds of `eq:independent` (`IndDb`, task 1)

* `inddb_pi3_lintegral`: the three-coordinate marginal of `Measure.pi` (lower-level, on a general
  space): `∫⁻ G(x 0, x 1, x 2) d(pi μ) = ∫⁻∫⁻∫⁻ G dμ dμ dμ`.
* `inddb_pair_lintegral`: for `i ≠ k`, `∫⁻ F(Z i, Z k) d productLaw = ∫⁻∫⁻ F dμ dμ`.
* `inddb_triple_lintegral`: for pairwise distinct `i, j, k`, `∫⁻ F(Z i, Z j, Z k) d productLaw`
  is the iterated integral over `μ ⊗ μ ⊗ μ`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X]

/-- Three-coordinate marginal of a product probability measure on `Fin 3 → X`. -/
theorem inddb_pi3_lintegral (μ : Measure X) [IsProbabilityMeasure μ]
    (G : X → X → X → ℝ≥0∞) (hG : Measurable (fun p : X × X × X => G p.1 p.2.1 p.2.2)) :
    ∫⁻ x : Fin 3 → X, G (x 0) (x 1) (x 2) ∂(Measure.pi fun _ : Fin 3 => μ) =
      ∫⁻ a : X, ∫⁻ b : X, ∫⁻ c : X, G a b c ∂μ ∂μ ∂μ := by
  have hsa := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0
  have hpi2 := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  have hΨ : Measurable (fun y : X × (Fin 2 → X) => G y.1 (y.2 0) (y.2 1)) := by
    have h1 : Measurable (fun y : X × (Fin 2 → X) => (y.1, y.2 0, y.2 1)) :=
      measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_snd).prodMk
        ((measurable_pi_apply 1).comp measurable_snd))
    exact hG.comp h1
  have hcomp : ∫⁻ x : Fin 3 → X, G (x 0) (x 1) (x 2) ∂(Measure.pi fun _ : Fin 3 => μ) =
      ∫⁻ y : X × (Fin 2 → X), G y.1 (y.2 0) (y.2 1)
        ∂(μ.prod (Measure.pi fun _ : Fin 2 => μ)) := by
    refine Eq.trans ?_ (hsa.lintegral_comp hΨ)
    apply lintegral_congr
    intro x
    rfl
  rw [hcomp, lintegral_prod _ hΨ.aemeasurable]
  congr 1
  funext a
  have hin : ∫⁻ w : Fin 2 → X, G a (w 0) (w 1)
      ∂(Measure.pi fun _ : Fin 2 => μ) =
        ∫⁻ b : X, ∫⁻ c : X, G a b c ∂μ ∂μ := by
    have hH : Measurable (fun p : X × X => G a p.1 p.2) :=
      (hG.comp (measurable_const.prodMk measurable_id))
    have e1 : ∫⁻ w : Fin 2 → X, G a (w 0) (w 1) ∂(Measure.pi fun _ : Fin 2 => μ) =
        ∫⁻ p : X × X, G a p.1 p.2 ∂(μ.prod μ) := hpi2.lintegral_comp hH
    rw [lintegral_prod _ hH.aemeasurable] at e1
    exact e1
  exact hin

/-- Pair marginal of the product law: for `i ≠ k` the pair `(Z i, Z k)` has law `μ ⊗ μ`. -/
theorem inddb_pair_lintegral {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)] {i k : Fin N} (hik : i ≠ k)
    (F : Phase → Phase → ℝ≥0∞) (hF : Measurable (fun p : Phase × Phase => F p.1 p.2)) :
    ∫⁻ Z : Config N, F (Z i) (Z k) ∂(productLaw f s N) =
      ∫⁻ z : Phase, ∫⁻ w : Phase, F z w ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) := by
  have hmeas : Measurable (fun Z : Config N => (Z i, Z k)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply k)
  rw [inda_productLaw_eq]
  calc ∫⁻ Z : Config N, F (Z i) (Z k) ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)
      = ∫⁻ p : Phase × Phase, F p.1 p.2
          ∂(Measure.map (fun Z : Config N => (Z i, Z k))
            (Measure.pi fun _ : Fin N => vlasovMeasure f s)) :=
        (lintegral_map hF hmeas).symm
    _ = ∫⁻ p : Phase × Phase, F p.1 p.2 ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
        rw [indb_pi_pair_map hik]
    _ = _ := lintegral_prod _ hF.aemeasurable

/-- Triple marginal of the product law: for pairwise distinct `i, j, k` the triple
`(Z i, Z j, Z k)` has law `μ ⊗ μ ⊗ μ`. -/
theorem inddb_triple_lintegral {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)] {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (F : Phase → Phase → Phase → ℝ≥0∞)
    (hF : Measurable (fun p : Phase × Phase × Phase => F p.1 p.2.1 p.2.2)) :
    ∫⁻ Z : Config N, F (Z i) (Z j) (Z k) ∂(productLaw f s N) =
      ∫⁻ z : Phase, ∫⁻ w : Phase, ∫⁻ u : Phase, F z w u
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) := by
  let g : Fin 3 → Fin N := ![i, j, k]
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [g]
  have hφ : Measurable (fun Z : Config N => fun m : Fin 3 => Z (g m)) :=
    Measurable.of_eval (fun m => measurable_pi_apply (g m))
  have hG : Measurable (fun x : Fin 3 → Phase => F (x 0) (x 1) (x 2)) := by
    have h1 : Measurable (fun x : Fin 3 → Phase => (x 0, x 1, x 2)) :=
      (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
    exact hF.comp h1
  have e1 : ∫⁻ x : Fin 3 → Phase, F (x 0) (x 1) (x 2)
      ∂(Measure.pi fun _ : Fin 3 => vlasovMeasure f s) =
      ∫⁻ Z : Config N, F (Z i) (Z j) (Z k) ∂(productLaw f s N) := by
    rw [inda_productLaw_eq, ← inda_pi_map_comp_injective (vlasovMeasure f s) g hg,
      lintegral_map hG hφ]
    rfl
  rw [← e1]
  exact inddb_pi3_lintegral (vlasovMeasure f s) F hF

end RieszChaos.ProofsB
