module

public import RieszChaos.Infra.TV
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace RieszChaos.ProofsB

/-! # Basic total-variation contraction and subadditivity for `tvDistPaper`

Pushforward along a measurable map and measurable equivalences do not change
(or do not increase) `tvDistPaper`.  For products, changing one factor costs
at most the TV distance of that factor, so the TV distance of `n`-fold
products is at most `n` times the one-factor distance. -/

section Map

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Pushforward along a measurable map does not increase the paper's TV distance. -/
lemma zer_tv_map (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : α → β} (hg : Measurable g) :
    tvDistPaper (μ.map g) (ν.map g) ≤ tvDistPaper μ ν := by
  rw [tvDistPaper_eq_iSup_measurableSet]
  have : Nonempty {s : Set β // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine ciSup_le fun s => ?_
  have e1 : (μ.map g).real s.1 = μ.real (g ⁻¹' s.1) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hg s.2]
  have e2 : (ν.map g).real s.1 = ν.real (g ⁻¹' s.1) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hg s.2]
  rw [e1, e2]
  exact abs_measureReal_sub_le_tvDistPaper μ ν _ (hg s.2)

/-- A measurable equivalence preserves the paper's TV distance. -/
lemma zer_tv_equiv (e : α ≃ᵐ β) (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    tvDistPaper (μ.map e) (ν.map e) = tvDistPaper μ ν := by
  apply le_antisymm (zer_tv_map μ ν e.measurable)
  have h := zer_tv_map (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

end Map

section Prod

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Real measure of a set in a product, sliced along the second coordinate:
`(μ ⊗ ν)(S) = ∫ μ(S^y) dν(y)`. -/
lemma zer_realProd_left (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {S : Set (X × Y)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ y, μ.real ((fun x => (x, y)) ⁻¹' S) ∂ν := by
  have hm : Measurable fun y => μ.real ((fun x => (x, y)) ⁻¹' S) :=
    (measurable_measure_prodMk_right (μ := μ) hS).ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun y => measureReal_nonneg)
    hm.aestronglyMeasurable, measureReal_def, Measure.prod_apply_symm hS]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]

/-- Real measure of a set in a product, sliced along the first coordinate:
`(μ ⊗ ν)(S) = ∫ ν(S_x) dμ(x)`. -/
lemma zer_realProd_right (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {S : Set (X × Y)} (hS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ x, ν.real (Prod.mk x ⁻¹' S) ∂μ := by
  have hm : Measurable fun x => ν.real (Prod.mk x ⁻¹' S) :=
    (measurable_measure_prodMk_left (ν := ν) hS).ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => measureReal_nonneg)
    hm.aestronglyMeasurable, measureReal_def, Measure.prod_apply hS]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _)]

/-- Changing the first factor of a product costs at most the factor's TV distance. -/
lemma zer_tv_prod_left (μ μ' : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν] :
    tvDistPaper (μ.prod ν) (μ'.prod ν) ≤ tvDistPaper μ μ' := by
  have : Nonempty {s : Set (X × Y) // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  rw [tvDistPaper_eq_iSup_measurableSet]
  refine ciSup_le fun s => ?_
  have hs := s.2
  have hsec : ∀ y, MeasurableSet ((fun x => (x, y)) ⁻¹' s.1) := fun y =>
    (measurable_prodMk_right (y := y)) hs
  have hbd : ∀ y, |μ.real ((fun x => (x, y)) ⁻¹' s.1) - μ'.real ((fun x => (x, y)) ⁻¹' s.1)|
      ≤ tvDistPaper μ μ' := fun y => abs_measureReal_sub_le_tvDistPaper μ μ' _ (hsec y)
  have hm : Measurable fun y => μ.real ((fun x => (x, y)) ⁻¹' s.1) :=
    (measurable_measure_prodMk_right (μ := μ) hs).ennreal_toReal
  have hm' : Measurable fun y => μ'.real ((fun x => (x, y)) ⁻¹' s.1) :=
    (measurable_measure_prodMk_right (μ := μ') hs).ennreal_toReal
  have hint : Integrable (fun y => μ.real ((fun x => (x, y)) ⁻¹' s.1)) ν :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hint' : Integrable (fun y => μ'.real ((fun x => (x, y)) ⁻¹' s.1)) ν :=
    Integrable.of_bound hm'.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [zer_realProd_left μ ν hs, zer_realProd_left μ' ν hs, ← integral_sub hint hint']
  have hc := norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun y => μ.real ((fun x => (x, y)) ⁻¹' s.1) - μ'.real ((fun x => (x, y)) ⁻¹' s.1))
    (C := tvDistPaper μ μ') (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hbd y)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hc
  exact hc

/-- Changing the second factor of a product costs at most the factor's TV distance. -/
lemma zer_tv_prod_right (μ : Measure X) (ν ν' : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    tvDistPaper (μ.prod ν) (μ.prod ν') ≤ tvDistPaper ν ν' := by
  have : Nonempty {s : Set (X × Y) // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  rw [tvDistPaper_eq_iSup_measurableSet]
  refine ciSup_le fun s => ?_
  have hs := s.2
  have hsec : ∀ x, MeasurableSet (Prod.mk x ⁻¹' s.1) := fun x =>
    (measurable_prodMk_left (x := x)) hs
  have hbd : ∀ x, |ν.real (Prod.mk x ⁻¹' s.1) - ν'.real (Prod.mk x ⁻¹' s.1)|
      ≤ tvDistPaper ν ν' := fun x => abs_measureReal_sub_le_tvDistPaper ν ν' _ (hsec x)
  have hm : Measurable fun x => ν.real (Prod.mk x ⁻¹' s.1) :=
    (measurable_measure_prodMk_left (ν := ν) hs).ennreal_toReal
  have hm' : Measurable fun x => ν'.real (Prod.mk x ⁻¹' s.1) :=
    (measurable_measure_prodMk_left (ν := ν') hs).ennreal_toReal
  have hint : Integrable (fun x => ν.real (Prod.mk x ⁻¹' s.1)) μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hint' : Integrable (fun x => ν'.real (Prod.mk x ⁻¹' s.1)) μ :=
    Integrable.of_bound hm'.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [zer_realProd_right μ ν hs, zer_realProd_right μ ν' hs, ← integral_sub hint hint']
  have hc := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => ν.real (Prod.mk x ⁻¹' s.1) - ν'.real (Prod.mk x ⁻¹' s.1))
    (C := tvDistPaper ν ν') (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hbd x)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hc
  exact hc

/-- Subadditivity over a pair of products. -/
lemma zer_tv_prod (μ μ' : Measure X) (ν ν' : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    tvDistPaper (μ.prod ν) (μ'.prod ν') ≤ tvDistPaper μ μ' + tvDistPaper ν ν' :=
  le_trans (tvDistPaper_triangle (μ.prod ν) (μ'.prod ν) (μ'.prod ν'))
    (add_le_add (zer_tv_prod_left μ μ' ν) (zer_tv_prod_right μ' ν ν'))

end Prod

section Pi

variable {α : Type*} [MeasurableSpace α]

/-- The paper's TV distance of `n`-fold product laws is at most `n` times the
one-factor distance. -/
lemma zer_tv_pi (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    tvDistPaper (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => ν)
      ≤ (n : ℝ) * tvDistPaper μ ν := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty, Measure.pi_of_empty]
    simp
  | succ n ih =>
    have hP : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0)
        (Measure.pi fun _ : Fin (n + 1) => μ) (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have hQ : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0)
        (Measure.pi fun _ : Fin (n + 1) => ν) (ν.prod (Measure.pi fun _ : Fin n => ν)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0
    rw [← zer_tv_equiv (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0)]
    rw [hP.map_eq, hQ.map_eq]
    have h1 := zer_tv_prod μ ν (Measure.pi fun _ : Fin n => μ) (Measure.pi fun _ : Fin n => ν)
    calc _ ≤ _ := h1
      _ ≤ tvDistPaper μ ν + (n : ℝ) * tvDistPaper μ ν := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * tvDistPaper μ ν := by push_cast; ring

end Pi

end RieszChaos.ProofsB
