module

public import RieszChaos.ProofsB.SoftReverse.RvsDefs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- The image of the product law under the coordinatewise map `E_N` is the product of the
image laws. -/
theorem rvs_tra_map_pi {Ω : Type*} [MeasurableSpace Ω] {m N : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → RvsV m) (he : Measurable e) :
    (Measure.pi fun _ : Fin N => μ).map (fun Z : Fin N → Ω => fun i => e (Z i))
      = Measure.pi fun _ : Fin N => μ.map e :=
  Measure.pi_map_pi fun _ => he.aemeasurable

/-- The image of a probability measure is a probability measure. -/
lemma rvs_tra_map_isProb {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → RvsV m) (he : Measurable e) :
    IsProbabilityMeasure (μ.map e) :=
  inferInstance

/-- Centring transfers to the image law. -/
lemma rvs_tra_map_mean {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → RvsV m) (he : Measurable e)
    (he0 : ∫ z, e z ∂μ = 0) :
    ∫ x, x ∂(μ.map e) = 0 := by
  rw [integral_map (f := fun x : RvsV m => x) he.aemeasurable
    (Measurable.aestronglyMeasurable measurable_id)]
  exact he0

/-- Identity covariance transfers to the image law. -/
lemma rvs_tra_map_cov {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → RvsV m) (he : Measurable e)
    (hcov : ∀ a b : RvsV m, ∫ z, inner ℝ (e z) a * inner ℝ (e z) b ∂μ = inner ℝ a b)
    (a b : RvsV m) :
    ∫ x, inner ℝ x a * inner ℝ x b ∂(μ.map e) = inner ℝ a b := by
  have hm : Measurable (fun x : RvsV m => inner ℝ x a * inner ℝ x b) :=
    (measurable_id.inner measurable_const).mul (measurable_id.inner measurable_const)
  rw [integral_map he.aemeasurable hm.aestronglyMeasurable]
  exact hcov a b

/-- A uniform bound on `e` transfers almost everywhere to the image law. -/
lemma rvs_tra_map_bdd {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → RvsV m) (he : Measurable e)
    {C : ℝ} (hC : ∀ z, ‖e z‖ ≤ C) :
    ∀ᵐ x ∂(μ.map e), ‖x‖ ≤ C :=
  (ae_map_iff he.aemeasurable (measurableSet_le measurable_norm measurable_const)).mpr
    (ae_of_all _ fun z => hC z)

/-- A uniform bound on `h ∘ e` transfers almost everywhere to the image law. -/
lemma rvs_tra_map_bdd_h {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → RvsV m) (he : Measurable e)
    (h : RvsV m →L[ℝ] RvsV m) {R : ℝ} (hR : ∀ z, ‖h (e z)‖ ≤ R) :
    ∀ᵐ x ∂(μ.map e), ‖h x‖ ≤ R :=
  (ae_map_iff he.aemeasurable
      (measurableSet_le (h.continuous.measurable.norm) measurable_const)).mpr
    (ae_of_all _ fun z => hR z)

/-- A uniform bound on the bilinear pairing `⟪e z, h (e w)⟫` transfers to the image law
in the iterated almost-everywhere form `∀ᵐ x, ∀ᵐ y, |⟪x, h y⟫| ≤ L`. -/
lemma rvs_tra_map_inner {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → RvsV m) (he : Measurable e)
    (h : RvsV m →L[ℝ] RvsV m) {L : ℝ} (hL : ∀ z w, |inner ℝ (e z) (h (e w))| ≤ L) :
    ∀ᵐ x ∂(μ.map e), ∀ᵐ y ∂(μ.map e), |inner ℝ x (h y)| ≤ L := by
  have hset : MeasurableSet {p : RvsV m × RvsV m | |inner ℝ p.1 (h p.2)| ≤ L} :=
    measurableSet_le
      (continuous_abs.measurable.comp
        (measurable_fst.inner (h.continuous.measurable.comp measurable_snd)))
      measurable_const
  have hprod : ∀ᵐ p ∂((μ.map e).prod (μ.map e)), |inner ℝ p.1 (h p.2)| ≤ L := by
    rw [Measure.map_prod_map μ μ he he]
    rw [ae_map_iff (he.prodMap he).aemeasurable hset]
    exact ae_of_all _ fun p => hL p.1 p.2
  exact Measure.ae_ae_of_ae_prod hprod

end RieszChaos.ProofsB
