module

public import RieszChaos.ProofsB.Dense.DiagonalRelative

/-! # Tonelli for two times and a retained pair of phase points -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

/-- Move the time pair outside a positive physical-pair integral.
The measures can already include restriction to compact phase cells. -/
theorem dense_ordered_pair_tonelli {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite ρ]
    (F : (A×B)×C→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z,∫⁻ a,∫⁻ b,F ((a,b),z) ∂ν ∂μ ∂ρ) =
      ∫⁻ a,∫⁻ b,∫⁻ z,F ((a,b),z) ∂ρ ∂ν ∂μ := by
  have hF' : Measurable (Function.uncurry (fun (p : A×B) (z : C)=>F (p,z))) := hF
  calc
    _ = ∫⁻ z,∫⁻ p : A×B,F (p,z) ∂(μ.prod ν) ∂ρ := by
      apply lintegral_congr
      intro z
      have hz : Measurable (fun p : A×B=>F (p,z)) := hF.comp (measurable_id.prodMk measurable_const)
      exact (lintegral_prod _ hz.aemeasurable).symm
    _ = ∫⁻ p : A×B,∫⁻ z,F (p,z) ∂ρ ∂(μ.prod ν) :=
      (lintegral_lintegral_swap (μ:=μ.prod ν) (ν:=ρ) hF'.aemeasurable).symm
    _ = _ := lintegral_prod _ (hF'.lintegral_prod_right (ν:=ρ)).aemeasurable

/-- A sectional bound valid on the two restricted time measures passes
through the initial-pair and two-time integrals. -/
theorem dense_ordered_pair_integral_le {A B C E : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace E]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) (ζ : Measure E)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite ζ]
    (F : (A×B)×C→ℝ≥0∞) (G : (A×B)×E→ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) {K : ℝ≥0∞}
    (h : ∀ᵐ a ∂μ,∀ᵐ b ∂ν,(∫⁻ z,F ((a,b),z) ∂ρ) ≤ K*(∫⁻ w,G ((a,b),w) ∂ζ)) :
    (∫⁻ z,∫⁻ a,∫⁻ b,F ((a,b),z) ∂ν ∂μ ∂ρ) ≤
      K*(∫⁻ w,∫⁻ a,∫⁻ b,G ((a,b),w) ∂ν ∂μ ∂ζ) := by
  rw [dense_ordered_pair_tonelli μ ν ρ F hF,dense_ordered_pair_tonelli μ ν ζ G hG]
  have H : Measurable (fun p : A×B => ∫⁻ w,G (p,w) ∂ζ) :=
    hG.lintegral_prod_right'
  calc
    _ ≤ ∫⁻ a,∫⁻ b,K*(∫⁻ w,G ((a,b),w) ∂ζ) ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [h] with a ha
      exact lintegral_mono_ae ha
    _ = _ := by
      have hstyle (a : A) : Measurable (fun b : B=>∫⁻ w,G ((a,b),w) ∂ζ) :=
        H.comp (show Measurable (fun b : B=>(a,b)) from measurable_const.prodMk measurable_id)
      have heq (a : A) : (∫⁻ b,K*(∫⁻ w,G ((a,b),w) ∂ζ) ∂ν) =
          K*(∫⁻ b,∫⁻ w,G ((a,b),w) ∂ζ ∂ν) := lintegral_const_mul _ (hstyle a)
      simp_rw [heq]
      exact lintegral_const_mul _ (H.lintegral_prod_right' (ν:=ν))

end RieszChaos.ProofsB
