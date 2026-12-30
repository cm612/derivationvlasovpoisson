module

public import RieszChaos.ProofsB.S10.R0.S10RowsR0Aux
public import RieszChaos.ProofsB.IndAPi

/-!
# Product-law marginals for pair and triple evaluations

`lintegral_pair_productLaw` and `lintegral_triple_productLaw` rewrite
`∫⁻ Z, F (Z i) (Z k)` and `∫⁻ Z, F (Z i) (Z j) (Z k)` under `productLaw`
as iterated integrals over `vlasovMeasure f s`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-- Marginal over an injective family of coordinates of a finite product
measure, in `lintegral` form. -/
lemma lintegral_marginal_comp_injective {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {M N : Type*} [Fintype M] [Fintype N] (g : M → N) (hg : Function.Injective g)
    (F : (M → X) → ENNReal) (hF : Measurable F) :
    ∫⁻ x : N → X, F (fun j => x (g j)) ∂(Measure.pi fun _ : N => μ) =
      ∫⁻ y : M → X, F y ∂(Measure.pi fun _ : M => μ) := by
  have hmeas : Measurable (fun (x : N → X) (j : M) => x (g j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply (g j))
  rw [← lintegral_map hF hmeas]
  rw [RieszChaos.ProofsB.inda_pi_map_comp_injective μ g hg]

/-- The two-coordinate product measure as an iterated `lintegral`. -/
lemma lintegral_fin2_prod {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (G : X → X → ENNReal)
    (hG : Measurable (fun p : X × X => G p.1 p.2)) :
    ∫⁻ y : Fin 2 → X, G (y 0) (y 1) ∂(Measure.pi fun _ : Fin 2 => μ) =
      ∫⁻ z, ∫⁻ w, G z w ∂μ ∂μ := by
  let H : X × X → ENNReal := fun p => G p.1 p.2
  have hH : Measurable H := hG
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  have hcomp := hmp.lintegral_comp hH
  have hcongr : (∫⁻ y : Fin 2 → X, H ((MeasurableEquiv.piFinTwo (fun _ : Fin 2 => X)) y)
        ∂(Measure.pi fun _ : Fin 2 => μ)) =
      ∫⁻ y : Fin 2 → X, G (y 0) (y 1) ∂(Measure.pi fun _ : Fin 2 => μ) := by
    apply lintegral_congr
    intro y
    rfl
  rw [← hcongr, hcomp, lintegral_prod H hH.aemeasurable]

/-- The three-coordinate product measure as an iterated `lintegral`. -/
lemma lintegral_fin3_prod {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (G : X → X → X → ENNReal)
    (hG : Measurable (fun p : X × X × X => G p.1 p.2.1 p.2.2)) :
    ∫⁻ y : Fin 3 → X, G (y 0) (y 1) (y 2) ∂(Measure.pi fun _ : Fin 3 => μ) =
      ∫⁻ a : X, ∫⁻ b : X, ∫⁻ c : X, G a b c ∂μ ∂μ ∂μ := by
  have hsa := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0
  have hpi2 := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  have hΨ : Measurable (fun y : X × (Fin 2 → X) => G y.1 (y.2 0) (y.2 1)) := by
    have h1 : Measurable (fun y : X × (Fin 2 → X) => (y.1, y.2 0, y.2 1)) :=
      measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_snd).prodMk
        ((measurable_pi_apply 1).comp measurable_snd))
    exact hG.comp h1
  have hcomp : ∫⁻ x : Fin 3 → X, G (x 0) (x 1) (x 2)
        ∂(Measure.pi fun _ : Fin 3 => μ) =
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
      hG.comp (measurable_const.prodMk measurable_id)
    have e1 : ∫⁻ w : Fin 2 → X, G a (w 0) (w 1)
        ∂(Measure.pi fun _ : Fin 2 => μ) =
        ∫⁻ p : X × X, G a p.1 p.2 ∂(μ.prod μ) := by
      have hcomp2 := hpi2.lintegral_comp hH
      simpa [Function.comp_def] using hcomp2
    rw [e1, lintegral_prod _ hH.aemeasurable]
  exact hin

/-- Pair marginal of the product law in `lintegral` form. -/
lemma lintegral_pair_productLaw {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)] {i k : Fin N} (hik : i ≠ k)
    (F : Phase → Phase → ENNReal)
    (hF : Measurable (fun p : Phase × Phase => F p.1 p.2)) :
    ∫⁻ Z : Config N, F (Z i) (Z k) ∂(productLaw f s N) =
      ∫⁻ z : Phase, ∫⁻ w : Phase, F z w ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) := by
  rw [productLaw_eq_pi]
  let g : Fin 2 → Fin N := fun j => if j = 0 then i else k
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [g, hik.symm]
  let F2 : (Fin 2 → Phase) → ENNReal := fun y => F (y 0) (y 1)
  have hF2 : Measurable F2 := by
    have hpair : Measurable (fun y : Fin 2 → Phase => (y 0, y 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    exact hF.comp hpair
  have hmarg := lintegral_marginal_comp_injective (μ := vlasovMeasure f s) g hg F2 hF2
  have hfun : (fun Z : Config N => F (Z i) (Z k)) =
      fun Z : Config N => F2 (fun j : Fin 2 => Z (g j)) := by
    funext Z
    simp only [F2, g]
    norm_num
  rw [hfun, hmarg, lintegral_fin2_prod]
  exact hF

/-- Triple marginal of the product law in `lintegral` form. -/
lemma lintegral_triple_productLaw {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)] {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (F : Phase → Phase → Phase → ENNReal)
    (hF : Measurable (fun p : Phase × Phase × Phase => F p.1 p.2.1 p.2.2)) :
    ∫⁻ Z : Config N, F (Z i) (Z j) (Z k) ∂(productLaw f s N) =
      ∫⁻ z : Phase, ∫⁻ w : Phase, ∫⁻ u : Phase,
        F z w u ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) := by
  rw [productLaw_eq_pi]
  let g : Fin 3 → Fin N := fun m => if m = 0 then i else if m = 1 then j else k
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [g, hij.symm, hik.symm, hjk.symm]
  let F3 : (Fin 3 → Phase) → ENNReal := fun y => F (y 0) (y 1) (y 2)
  have hF3 : Measurable F3 := by
    have htriple : Measurable (fun y : Fin 3 → Phase => (y 0, y 1, y 2)) :=
      (measurable_pi_apply 0).prodMk
        ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
    exact hF.comp htriple
  have hmarg := lintegral_marginal_comp_injective (μ := vlasovMeasure f s) g hg F3 hF3
  have hfun : (fun Z : Config N => F (Z i) (Z j) (Z k)) =
      fun Z : Config N => F3 (fun m : Fin 3 => Z (g m)) := by
    funext Z
    simp only [F3, g]
    norm_num
  rw [hfun, hmarg, lintegral_fin3_prod]
  exact hF

end RieszChaos.ProofsB.S10
