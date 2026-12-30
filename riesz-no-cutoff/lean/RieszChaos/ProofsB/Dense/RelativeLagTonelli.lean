module

public import RieszChaos.ProofsB.Dense.OrderedPairTonelli

/-! # Put the lag and relative velocity in kinetic convolution order -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

/-- Regroup the four integrals after the physical two-body shear. -/
theorem dense_relative_lag_tonelli {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (ζ : Measure D)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite ζ]
    (F : (A×B)×(C×D)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ c,∫⁻ d,∫⁻ a,∫⁻ b,F ((a,b),(c,d)) ∂ν ∂μ ∂ζ ∂ρ) =
      ∫⁻ a,∫⁻ c,∫⁻ b,∫⁻ d,F ((a,b),(c,d)) ∂ζ ∂ν ∂ρ ∂μ := by
  have h : Measurable (fun p : ((C×D)×A)×B =>
      F ((p.1.2,p.2),p.1.1)) := by
    exact hF.comp (((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_fst.comp measurable_fst))
  have h1 : (∫⁻ c,∫⁻ d,∫⁻ a,∫⁻ b,F ((a,b),(c,d)) ∂ν ∂μ ∂ζ ∂ρ) =
      ∫⁻ p : C×D,∫⁻ a,∫⁻ b,F ((a,b),p) ∂ν ∂μ ∂(ρ.prod ζ) :=
    (lintegral_prod _ h.lintegral_prod_right'.lintegral_prod_right'.aemeasurable).symm
  rw [h1,dense_ordered_pair_tonelli μ ν (ρ.prod ζ) F hF]
  apply lintegral_congr
  intro a
  have ha (b : B) : Measurable (fun p : C×D=>F ((a,b),p)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have ea (b : B) : (∫⁻ p : C×D,F ((a,b),p) ∂(ρ.prod ζ)) =
      ∫⁻ c,∫⁻ d,F ((a,b),(c,d)) ∂ζ ∂ρ := lintegral_prod _ (ha b).aemeasurable
  simp_rw [ea]
  have H : Measurable (fun p : (B×C)×D=>F ((a,p.1.1),(p.1.2,p.2))) :=
    hF.comp ((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have H' : Measurable (Function.uncurry (fun (b : B) (c : C)=>∫⁻ d,F ((a,b),(c,d)) ∂ζ)) :=
    H.lintegral_prod_right'
  exact lintegral_lintegral_swap H'.aemeasurable

end RieszChaos.ProofsB
