module

public import RieszChaos.ProofsB.InfoGram.FiniteDataGrid
public import RieszChaos.ProofsB.InfoGram.BlockAveraging

/-! # The finite- and smooth-regularity laws on the same product space -/

@[expose] public section
namespace RieszChaos
open MeasureTheory

noncomputable def infoGram_finite_product_datum (M : ℕ) (T : ℝ)
    (ell : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (x : (∀ j, ParameterSpace (ell j)) → FixedDatumRaw)
    (hx : ∀ p, (∀ j, p j ∈ parameterBox (a j) (ell j)) → IsFiniteFixedDatum M T (x p)) :
    InfoGramFiniteDataLaw M T where
  Ω := ∀ j, ParameterSpace (ell j)
  mΩ := inferInstance
  μ := Measure.infinitePi fun j => uniformParameterMeasure (a j) (ell j)
  prob := by
    letI (j : ℕ) : IsProbabilityMeasure (uniformParameterMeasure (a j) (ell j)) :=
      isProbabilityMeasure_uniformParameterMeasure (ha j)
    infer_instance
  datum := x
  datum_ae := (infoGram_all_blocks_in_box ell a ha).mono hx

noncomputable def infoGram_smooth_product_datum (T : ℝ)
    (ell : ℕ → ℕ) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j)
    (x : (∀ j, ParameterSpace (ell j)) → FixedDatumRaw)
    (hx : ∀ p, (∀ j, p j ∈ parameterBox (a j) (ell j)) → IsSmoothFixedDatum T (x p))
    (h0 : Measurable (fun p => fixedDatumInitial (x p)))
    (hf : Measurable (fun p => fixedDatumProfile (x p)))
    (hS : Measurable (fun p => fixedDatumFlows (x p)))
    (hE : ∀ N choice t u, Measurable (fun p =>
      fixedEventProbability N choice (fixedDatumFlows (x p) N) (fixedDatumProfile (x p)) t u)) :
    FixedDataLaw T where
  Ω := ∀ j, ParameterSpace (ell j)
  mΩ := inferInstance
  μ := Measure.infinitePi fun j => uniformParameterMeasure (a j) (ell j)
  prob := by
    letI (j : ℕ) : IsProbabilityMeasure (uniformParameterMeasure (a j) (ell j)) :=
      isProbabilityMeasure_uniformParameterMeasure (ha j)
    infer_instance
  initial := fun p => fixedDatumInitial (x p)
  profile := fun p => fixedDatumProfile (x p)
  flows := fun p => fixedDatumFlows (x p)
  datum_ae := (infoGram_all_blocks_in_box ell a ha).mono hx
  measurable_initial := h0
  measurable_profile := hf
  measurable_flows := hS
  event_measurable := hE

end RieszChaos
