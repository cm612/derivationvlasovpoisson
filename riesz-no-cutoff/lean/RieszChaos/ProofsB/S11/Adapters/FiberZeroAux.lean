module

public import RieszChaos.ProofsB.S11.Adapters.FiberProduct

/-!
# Fibre geometry at `u = 0` without `S5FiberInput`

At `u = 0` the predicted paths start at their initial values, so
`fiberX(0,Z,z) = position z` and `fiberRel(0,Z,z) = |position z - position (Z i)|`.
The fibre kernel is then a radial spatial function; its measurability and
radial form are recorded here without `S5FiberInput` (which is false in the
velocity direction at `u = 0`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11.Adapters

open RieszChaos
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.S11

lemma fiberX_zero_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (hsprof : s ∈ profileTimeInterval T) (_u : ℝ) (Z : Config N) (z : Phase) :
    fiberX α χ row flow n s N i j 0 Z z = position z := by
  unfold fiberX predictedPos
  rw [predictedPath_zero flow.characteristic hsprof χ row n N i j j (Function.update Z j z)]
  simp

lemma fiberTarget_zero_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (hij : i ≠ j) (hsprof : s ∈ profileTimeInterval T) (Z : Config N) :
    fiberTarget α χ row flow n s N i j 0 Z = position (Z i) := by
  unfold fiberTarget predictedPos
  rw [predictedPath_zero flow.characteristic hsprof χ row n N i j i (Function.update Z j 0)]
  simp [Function.update_of_ne hij]

lemma fiberRel_zero_eq
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (hij : i ≠ j) (hsprof : s ∈ profileTimeInterval T) (Z : Config N) (z : Phase) :
    fiberRel α χ row flow n s N i j 0 Z z = ‖position z - position (Z i)‖ := by
  unfold fiberRel
  rw [fiberX_zero_eq hsprof 0 Z z, fiberTarget_zero_eq hij hsprof Z]

/-- The set of phases with a prescribed position has zero
`oneParticleMeasure` (the density `f s` is absolutely continuous with respect
to Lebesgue measure on `Phase = Pos × Pos`). -/
lemma oneParticleMeasure_position_eq_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (x0 : Pos) :
    oneParticleMeasure (f s) {z : Phase | position z = x0} = 0 := by
  classical
  have hAmeas : MeasurableSet {z : Phase | position z = x0} := by
    have h : {z : Phase | position z = x0} = position ⁻¹' ({x0} : Set Pos) := rfl
    rw [h]
    exact (measurableSet_singleton x0).preimage continuous_fst.measurable
  have hvol : (volume : Measure Phase) {z : Phase | position z = x0} = 0 := by
    have hEq : {z : Phase | position z = x0} =
        ({x0} : Set Pos) ×ˢ (Set.univ : Set Pos) := by
      ext z
      simp [position]
    rw [hEq, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton]
    simp
  unfold oneParticleMeasure
  rw [withDensity_apply _ hAmeas]
  exact setLIntegral_measure_zero _ _ hvol

/-- At `u = 0`, `fiberGoodK` is the indicator of the measurable good set
times the truncated `k_2` profile in the position difference. -/
lemma fiberGoodK_zero_eq_indicator
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (hij : i ≠ j) (hsprof : s ∈ profileTimeInterval T) (Z : Config N) :
    fiberGoodK α χ row flow n s N i j 0 Z =
      ({z : Phase | fiberGood α T f χ row flow n s N i j Z z}).indicator
        (fun z : Phase =>
          if ‖position z - position (Z i)‖ ≤ 2 * signRstar row N then
            (signA row N + ‖position z - position (Z i)‖) ^
              (-(2 : ℝ) + (row.d : ℝ))
          else 0) := by
  classical
  funext z
  by_cases hz : fiberGood α T f χ row flow n s N i j Z z
  · rw [fiberGoodK_eq_of_mem (u := 0) (Z := Z) (z := z) hz]
    have hrel := fiberRel_zero_eq (α := α) (T := T) (f := f) (χ := χ) (row := row)
      (flow := flow) (n := n) (s := s) (N := N) (i := i) (j := j) hij hsprof Z z
    have hrelG : fiberRelGood α χ row flow n s N i j 0 Z z =
        ‖position z - position (Z i)‖ := by
      rw [fiberRelGood_eq_of_mem (u := 0) (Z := Z) (z := z) hz, hrel]
    simp only [fiberKSum, fiberK, hrelG, zero_mul, zero_add]
    rw [Set.indicator_of_mem hz]
  · rw [fiberGoodK_eq_zero_of_not_mem (u := 0) (Z := Z) (z := z) hz]
    rw [Set.indicator_of_notMem hz]

/-- Measurability of `fiberGoodK` at `u = 0` from the global measurability of
`PredictionGood`. -/
lemma measurable_fiberGoodK_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} (hij : i ≠ j) (hsprof : s ∈ profileTimeInterval T)
    (hN : 1 ≤ N)
    (hgood : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z})
    (Z : Config N) :
    Measurable (fiberGoodK α χ row flow n s N i j 0 Z) := by
  classical
  have hGmeas : MeasurableSet {z : Phase | fiberGood α T f χ row flow n s N i j Z z} := by
    have hEq : {z : Phase | fiberGood α T f χ row flow n s N i j Z z} =
        (Function.update Z j) ⁻¹' {Z' : Config N | PredictionGood 1 α T f χ flow s N Z'} := rfl
    rw [hEq]
    exact hgood.preimage (measurable_update Z)
  have hYmeas : Measurable (fun z : Phase => ‖position z - position (Z i)‖) := by
    have hpos : Continuous (fun z : Phase => position z) := continuous_fst
    have hsub : Continuous (fun z : Phase => position z - position (Z i)) :=
      hpos.sub continuous_const
    exact hsub.measurable.norm
  have ha_pos : 0 < signA row N := signA_pos row hN
  have hbase_pos : ∀ z : Phase, 0 < signA row N + ‖position z - position (Z i)‖ := by
    intro z
    have : 0 ≤ ‖position z - position (Z i)‖ := norm_nonneg _
    linarith
  have hbase_meas : Measurable (fun z : Phase =>
      signA row N + ‖position z - position (Z i)‖) :=
    measurable_const.add hYmeas
  have hpow_meas : Measurable (fun z : Phase =>
      (signA row N + ‖position z - position (Z i)‖) ^ (-(2 : ℝ) + (row.d : ℝ))) := by
    have hEq : (fun z : Phase =>
          (signA row N + ‖position z - position (Z i)‖) ^ (-(2 : ℝ) + (row.d : ℝ))) =
        fun z : Phase => Real.exp
          (Real.log (signA row N + ‖position z - position (Z i)‖) *
            (-(2 : ℝ) + (row.d : ℝ))) := by
      funext z
      rw [Real.rpow_def_of_pos (hbase_pos z)]
    rw [hEq]
    exact Real.continuous_exp.measurable.comp
      ((Real.measurable_log.comp hbase_meas).mul measurable_const)
  have hinside : Measurable (fun z : Phase =>
      if ‖position z - position (Z i)‖ ≤ 2 * signRstar row N then
        (signA row N + ‖position z - position (Z i)‖) ^ (-(2 : ℝ) + (row.d : ℝ))
      else 0) := by
    exact Measurable.ite (measurableSet_le hYmeas measurable_const) hpow_meas measurable_const
  have hEq2 : fiberGoodK α χ row flow n s N i j 0 Z =
      ({z : Phase | fiberGood α T f χ row flow n s N i j Z z}).indicator
        (fun z : Phase =>
          if ‖position z - position (Z i)‖ ≤ 2 * signRstar row N then
            (signA row N + ‖position z - position (Z i)‖) ^ (-(2 : ℝ) + (row.d : ℝ))
          else 0) :=
    fiberGoodK_zero_eq_indicator hij hsprof Z
  rw [hEq2]
  exact hinside.indicator hGmeas
