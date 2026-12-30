module

public import RieszChaos.ProofsB.VarSup.SmoothData
public import RieszChaos.ProofsB.VarSup.TiltMass
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory

set_option maxHeartbeats 100000 in
/-- The series is jointly measurable on the full parameter and phase space. -/
theorem varSup_series_meas : Measurable (Function.uncurry varSupSeries) := by
  have hlayer (j : ℕ) : Measurable (fun v : VarSupParams × Phase => varSupLayer v.1 j v.2) := by
    unfold varSupLayer
    apply Finset.measurable_sum
    intro i _
    have hcoord : Measurable (fun x : ParameterSpace (varSupEll j) => x i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (varSupEll j) => ℝ) i).measurable
    exact (hcoord.comp ((measurable_pi_apply j).comp measurable_fst)).mul
      ((varSup_mesh_smooth j i).continuous.measurable.comp measurable_snd)
  exact (StronglyMeasurable.tsum (fun j => (hlayer j).stronglyMeasurable)).measurable

set_option maxHeartbeats 100000 in
/-- Normalization by the phase integral preserves joint measurability. -/
theorem varSup_datum_meas (L : ℝ) :
    Measurable (fun v : VarSupParams × Phase => varSupDatum L (varSupSeries v.1) v.2) := by
  have hbr : Continuous japaneseBracket := by
    unfold japaneseBracket phaseNormSq
    fun_prop
  have hv : Continuous (fun z : Phase => Real.sin (L * (velocity z) 0)) := by
    unfold velocity
    fun_prop
  have htilt : Measurable (fun v : VarSupParams × Phase => varSupTilt L (varSupSeries v.1) v.2) :=
    Real.continuous_exp.measurable.comp
      ((((hbr.measurable.comp measurable_snd).neg).add (hv.measurable.comp measurable_snd)).add
        varSup_series_meas)
  have hmass : Measurable (fun p : VarSupParams => ∫ z, varSupTilt L (varSupSeries p) z) :=
    htilt.stronglyMeasurable.integral_prod_right'.measurable
  exact htilt.div (hmass.comp measurable_fst)

/-- The normalized tilt is nonnegative at every parameter. -/
theorem varSup_datum_nonneg (L : ℝ) (p : VarSupParams) (z : Phase) :
    0 ≤ varSupDatum L (varSupSeries p) z := by
  unfold varSupDatum varSupTilt
  exact div_nonneg (Real.exp_nonneg _) (integral_nonneg (fun _ => Real.exp_nonneg _))

end RieszChaos.ProofsB
