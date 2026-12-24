module

public import RieszChaos.Setting.Linearised
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# From fixed-label two-time visits to the pair-measure visit bound

The two-time visit estimate of TeX `eq:visits` is stated for a fixed label
`z'`: the `μ₀`-measure of `{z | |X_t z − X_t z'| ≤ a ∧ |X_{t'} z − X_{t'} z'| ≤ a}`
is at most `R`.  The dyadic shell `L²` computation (`ShellNorm`) works with
the two-visit set in `μ₀ × μ₀`.  This module supplies the measure-theoretic
bridge: integrating the fixed-label section bound over `z'` against the
probability measure `μ₀` gives the same bound for the pair measure.
-/

@[expose] public section

set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-! ## Generic product-measure section bridge -/

/-- For a probability measure `μ` and a measurable set `S ⊆ X × X`, a
uniform bound `R` on all fixed-second-coordinate sections implies the same
bound for `(μ × μ)(S)`. -/
theorem measure_prod_le_of_sections_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {S : Set (X × X)}
    (hS : MeasurableSet S) {R : ℝ≥0∞}
    (hsec : ∀ x' : X, μ ((fun x : X => (x, x')) ⁻¹' S) ≤ R) :
    (μ.prod μ) S ≤ R := by
  rw [Measure.prod_apply_symm hS]
  calc ∫⁻ x', μ ((fun x : X => (x, x')) ⁻¹' S) ∂μ
      ≤ ∫⁻ _x', R ∂μ := lintegral_mono hsec
    _ = R := by
        rw [lintegral_const, measure_univ]
        simp

/-- Real-valued form of `measure_prod_le_of_sections_le`. -/
theorem measure_prod_real_le_of_sections_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {S : Set (X × X)}
    (hS : MeasurableSet S) {R : ℝ} (hR : 0 ≤ R)
    (hsec : ∀ x' : X,
      μ ((fun x : X => (x, x')) ⁻¹' S) ≤ ENNReal.ofReal R) :
    (μ.prod μ).real S ≤ R := by
  have h := measure_prod_le_of_sections_le hS hsec
  have hfin : ENNReal.ofReal R ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (μ.prod μ).real S = ((μ.prod μ) S).toReal := rfl
    _ ≤ (ENNReal.ofReal R).toReal := ENNReal.toReal_mono hfin h
    _ = R := ENNReal.toReal_ofReal hR

/-! ## The two-time pair visit set in the fixed Vlasov frame -/

/-- The pair two-time visit set
`{p : Phase × Phase | |X_t p.1 − X_t p.2| ≤ a ∧ |X_{t'} p.1 − X_{t'} p.2| ≤ a}`
in the fixed frame, where `X_t z = position (Φ t 0 z)`. -/
def pairVisitSet (Φ : ℝ → ℝ → Phase → Phase) (a t t' : ℝ) : Set (Phase × Phase) :=
  {p : Phase × Phase |
    ‖position (Φ t 0 p.1) - position (Φ t 0 p.2)‖ ≤ a ∧
      ‖position (Φ t' 0 p.1) - position (Φ t' 0 p.2)‖ ≤ a}

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Fixed-time continuity of the forward characteristic. -/
lemma continuous_flow_space_fixed_of_frame (hframe : IsVlasovFrame α T f Φ)
    {r : ℝ} (hr : r ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => Φ r 0 z) := by
  have hcont : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    hframe.characteristics.contDiffOn.continuousOn
  have hmap : MapsTo (fun z : Phase => (r, z)) (Set.univ : Set Phase)
      (profileTimeInterval T ×ˢ (Set.univ : Set Phase)) := by
    intro z _
    exact ⟨hr, mem_univ z⟩
  have hc : ContinuousOn (fun z : Phase => Φ r 0 z) (Set.univ : Set Phase) :=
    hcont.comp (continuousOn_const.prodMk continuousOn_id) hmap
  simpa only [continuousOn_univ] using hc

/-- The pair two-time visit set is measurable for times in the profile
interval. -/
theorem measurableSet_pairVisitSet (hframe : IsVlasovFrame α T f Φ)
    {t t' : ℝ} (ht : t ∈ profileTimeInterval T) (ht' : t' ∈ profileTimeInterval T)
    (a : ℝ) : MeasurableSet (pairVisitSet Φ a t t') := by
  have hc1 : Continuous (fun z : Phase => position (Φ t 0 z)) :=
    continuous_fst.comp (continuous_flow_space_fixed_of_frame hframe ht)
  have hc2 : Continuous (fun z : Phase => position (Φ t' 0 z)) :=
    continuous_fst.comp (continuous_flow_space_fixed_of_frame hframe ht')
  have hcont : Continuous (fun p : Phase × Phase =>
      (position (Φ t 0 p.1) - position (Φ t 0 p.2),
        position (Φ t' 0 p.1) - position (Φ t' 0 p.2))) :=
    ((hc1.comp continuous_fst).sub (hc1.comp continuous_snd)).prodMk
      ((hc2.comp continuous_fst).sub (hc2.comp continuous_snd))
  have hset : MeasurableSet {q : Pos × Pos | ‖q.1‖ ≤ a ∧ ‖q.2‖ ≤ a} :=
    ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)).measurableSet
  have hpre : pairVisitSet Φ a t t' =
      (fun p : Phase × Phase =>
        (position (Φ t 0 p.1) - position (Φ t 0 p.2),
          position (Φ t' 0 p.1) - position (Φ t' 0 p.2))) ⁻¹'
        {q : Pos × Pos | ‖q.1‖ ≤ a ∧ ‖q.2‖ ≤ a} := rfl
  rw [hpre]
  exact hset.preimage hcont.measurable

/-- Fixed-label visit bound implies the pair-measure visit bound in `μ₀ × μ₀`. -/
theorem pairVisit_measure_le_of_fixed
    (hframe : IsVlasovFrame α T f Φ) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {a t t' : ℝ} (ht : t ∈ profileTimeInterval T) (ht' : t' ∈ profileTimeInterval T)
    {R : ℝ≥0∞}
    (hfixed : ∀ z' : Phase,
      vlasovMeasure f 0 {z : Phase |
        ‖position (Φ t 0 z) - position (Φ t 0 z')‖ ≤ a ∧
          ‖position (Φ t' 0 z) - position (Φ t' 0 z')‖ ≤ a} ≤ R) :
    ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) (pairVisitSet Φ a t t') ≤ R :=
  measure_prod_le_of_sections_le (measurableSet_pairVisitSet hframe ht ht' a) hfixed

/-- Real-valued fixed-label visit bound implies the real pair-measure bound. -/
theorem pairVisit_measureReal_le_of_fixed
    (hframe : IsVlasovFrame α T f Φ) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {a t t' : ℝ} (ht : t ∈ profileTimeInterval T) (ht' : t' ∈ profileTimeInterval T)
    {R : ℝ} (hR : 0 ≤ R)
    (hfixed : ∀ z' : Phase,
      vlasovMeasure f 0 {z : Phase |
        ‖position (Φ t 0 z) - position (Φ t 0 z')‖ ≤ a ∧
          ‖position (Φ t' 0 z) - position (Φ t' 0 z')‖ ≤ a} ≤ ENNReal.ofReal R) :
    ((vlasovMeasure f 0).prod (vlasovMeasure f 0)).real (pairVisitSet Φ a t t') ≤ R :=
  measure_prod_real_le_of_sections_le (measurableSet_pairVisitSet hframe ht ht' a) hR hfixed

/-- `BaseProfile` wrapper of `pairVisit_measure_le_of_fixed`. -/
theorem pairVisit_measure_le_of_fixed_base
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {a t t' : ℝ} (ht : t ∈ profileTimeInterval T) (ht' : t' ∈ profileTimeInterval T)
    {R : ℝ≥0∞}
    (hfixed : ∀ z' : Phase,
      vlasovMeasure f 0 {z : Phase |
        ‖position (Φ t 0 z) - position (Φ t 0 z')‖ ≤ a ∧
          ‖position (Φ t' 0 z) - position (Φ t' 0 z')‖ ≤ a} ≤ R) :
    ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) (pairVisitSet Φ a t t') ≤ R := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  exact pairVisit_measure_le_of_fixed hframe ht ht' hfixed

/-- Real-valued `BaseProfile` wrapper of
`pairVisit_measureReal_le_of_fixed`. -/
theorem pairVisit_measureReal_le_of_fixed_base
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {a t t' : ℝ} (ht : t ∈ profileTimeInterval T) (ht' : t' ∈ profileTimeInterval T)
    {R : ℝ} (hR : 0 ≤ R)
    (hfixed : ∀ z' : Phase,
      vlasovMeasure f 0 {z : Phase |
        ‖position (Φ t 0 z) - position (Φ t 0 z')‖ ≤ a ∧
          ‖position (Φ t' 0 z) - position (Φ t' 0 z')‖ ≤ a} ≤ ENNReal.ofReal R) :
    ((vlasovMeasure f 0).prod (vlasovMeasure f 0)).real (pairVisitSet Φ a t t') ≤ R := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  exact pairVisit_measureReal_le_of_fixed hframe ht ht' hR hfixed

end RieszChaos.ProofsB
