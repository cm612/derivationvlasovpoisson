module
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter
open scoped Topology

/-- Measurability of spatial derivatives from measurability of the slices
in the parameter alone. No continuity or derivatives in the parameter
are needed. The argument reconstructs the derivative on a finite basis
from measurable forward difference quotients. -/
theorem measurable_spatial_fderiv {A X Y : Type*} [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (F : A → X → Y) (hm : ∀ x, Measurable (fun a=>F a x))
    (hd : ∀ a, Differentiable ℝ (F a)) (x : X) :
    Measurable (fun a=>fderiv ℝ (F a) x) := by
  let b := Module.finBasis ℝ X
  let k : ℕ → ℝ := fun n=>1/((n:ℝ)+1)
  have hk : Tendsto k atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_atTop_nhds_zero_nat ?_
    exact Eventually.of_forall fun n=>by simp [k]; positivity
  have hme (i : Fin (Module.finrank ℝ X)) :
      Measurable (fun a=>fderiv ℝ (F a) x (b i)) := by
    apply measurable_of_tendsto_metrizable (f:=fun n a=>(k n)⁻¹ • (F a (x+k n • b i)-F a x))
    · intro n
      exact measurable_const.smul ((hm _).sub (hm _))
    · apply tendsto_pi_nhds.mpr
      intro a
      have hline : HasDerivAt (fun s : ℝ=>x+s • b i) (b i) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const (b i)).const_add x
      have h := ((hd a (x+0 • b i)).hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero
      have hh := h.comp hk
      simpa only [zero_add,zero_smul,add_zero,Function.comp_def] using hh
  let c := fun i => (b.coord i).toContinuousLinearMap
  have he (a : A) : fderiv ℝ (F a) x =
      ∑ i, (c i).smulRight (fderiv ℝ (F a) x (b i)) := by
    ext y
    change _ = (ContinuousLinearMap.apply ℝ Y y) (∑ i, (c i).smulRight (fderiv ℝ (F a) x (b i)))
    rw [map_sum]
    simp only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smulRight_apply]
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum]
    congr 1
    funext i
    rw [map_smul]
    rfl
  rw [show (fun a=>fderiv ℝ (F a) x) =
      fun a=>∑ i, (c i).smulRight (fderiv ℝ (F a) x (b i)) from funext he]
  exact Finset.measurable_sum _ fun i _=>
    ((StrongDual.smulRightL ℝ X Y (c i)).continuous.measurable).comp (hme i)

end ChaosF.Proofs
