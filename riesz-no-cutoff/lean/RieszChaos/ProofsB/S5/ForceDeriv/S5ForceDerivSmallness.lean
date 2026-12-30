module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivExplicit
public import RieszChaos.ProofsB.S5.Local.S5LocalSmallness

/-!
# Application of the explicit order-one force constants to the local
smallness bundle

The explicit constant `forceOrderOneMajorant α χ hχ row` bounds `C 1` for
both actual structures (`lval = signB` and `lval = signBPrime`).  The
compiled partial `S5LocalSmallnessBundle` then gives all eight eventual
smallness conditions, including `Kloc < 1`, for these actual structures.
-/

@[expose] public section

open RieszChaos MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-- All eight local smallness conditions hold eventually with the explicit
order-one majorant on both sides. -/
theorem eventually_local_smallness_bundle_explicit
    {α : ℝ} (_hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
      LocalSmallnessCore row N C
        (forceOrderOneMajorant α χ hχ row) (forceOrderOneMajorant α χ hχ row) := by
  exact eventually_local_smallness_bundle row hrow (M := forceOrderOneMajorant α χ hχ row) hC

/-- Pointwise form for a fixed `N ≥ 1`: the actual explicit structures
satisfy the bundle once the majorant bundle holds. -/
theorem local_smallness_actual_structures
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N) {C : ℝ}
    (hb : LocalSmallnessCore row N C
      (forceOrderOneMajorant α χ hχ row) (forceOrderOneMajorant α χ hχ row)) :
    LocalSmallnessCore row N C
      ((orderOneForceDerivInputSignB hα hχ row hrow hd hdα hN).C 1)
      ((orderOneForceDerivInputSignBPrime hα hχ row hrow hd hdα hN).C 1) := by
  have hC0 := (orderOneForceDerivInputs_C_one hα hχ row hrow hd hdα hN).1
  have hC1 := (orderOneForceDerivInputs_C_one hα hχ row hrow hd hdα hN).2
  rwa [hC0, hC1]

/-- Eventual form, evaluated at the actual explicit structures at
`lval = signB row N` and `lval = signBPrime row N` for every `N ≥ 1`. -/
theorem eventually_local_smallness_actual_structures
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ (hN : 1 ≤ N),
      LocalSmallnessCore row N C
        ((orderOneForceDerivInputSignB hα hχ row hrow hd hdα hN).C 1)
        ((orderOneForceDerivInputSignBPrime hα hχ row hrow hd hdα hN).C 1) := by
  filter_upwards [eventually_local_smallness_bundle_explicit hα hχ row hrow hC]
    with N hb
  intro hN
  exact local_smallness_actual_structures hα hχ row hrow hd hdα hN hb


/-- Discharge of the eight smallness conditions via the compiled
`eventually_local_smallness_conditions_of_C1_bound` theorem. -/
theorem eventually_local_smallness_of_C1_bound_explicit
    {α : ℝ} (_hα : IsRieszExponent α) {χ : ℝ → ℝ} (_hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {M C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (hQ0 : PredictionScaledForceDerivInput α χ row N (signB row N) 1)
        (hQ1 : PredictionScaledForceDerivInput α χ row N (signBPrime row N) 1),
        hQ0.C 1 ≤ M → hQ1.C 1 ≤ M →
        LocalSmallnessCore row N C (hQ0.C 1) (hQ1.C 1) := by
  exact eventually_local_smallness_conditions_of_C1_bound row hrow (M := M) hC

/-- Concretely, the local contraction factor `Kloc = 9 M (C+1) N^(-a₀+κ)`
is eventually below one for the explicit majorant. -/
theorem eventually_Kloc_lt_one_explicit
    {α : ℝ} (_hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop,
      9 * forceOrderOneMajorant α χ hχ row *
        ((C + 1) * predictionTarget row N 0) < 1 := by
  filter_upwards [eventually_local_smallness_bundle
    row hrow (M := forceOrderOneMajorant α χ hχ row) hC] with N hb
  rcases hb with ⟨_, _, _, _, _, _, h7, _⟩
  exact h7

end RieszChaos
