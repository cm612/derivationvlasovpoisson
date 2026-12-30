module

public import RieszChaos.ProofsB.M3.MarkVelocity
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory
open scoped Topology

/-- In a finite dimensional real domain, the derivative of a jointly
measurable family of differentiable functions is jointly measurable. -/
theorem mthree_measurable_fderiv
    {A E F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {f : A → E → F}
    (hm : Measurable (Function.uncurry f)) (hd : ∀ a, Differentiable ℝ (f a)) :
    Measurable (fun p : A × E => fderiv ℝ (f p.1) p.2) := by
  let b := Module.finBasis ℝ E
  let e := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have he : Tendsto e atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    exact Eventually.of_forall fun n => by
      have hn : 0 < e n := by dsimp [e]; positivity
      simpa using hn.ne'
  have hcoord (u : E) : Measurable (fun p : A × E => fderiv ℝ (f p.1) p.2 u) := by
    let D := fun n (p : A × E) => (e n)⁻¹ • (f p.1 (p.2 + e n • u) - f p.1 p.2)
    apply measurable_of_tendsto_metrizable (f := D)
    · intro n
      exact measurable_const.smul ((hm.comp (measurable_fst.prodMk
        (measurable_snd.add measurable_const))).sub hm)
    · apply tendsto_pi_nhds.mpr
      intro p
      let l := fun t : ℝ => p.2 + t • u
      have hl : HasDerivAt l u 0 := by
        simpa [l] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add p.2
      have hf : HasDerivAt (f p.1 ∘ l) (fderiv ℝ (f p.1) p.2 u) 0 :=
        ((hd p.1 p.2).hasFDerivAt).comp_hasDerivAt_of_eq 0 hl (by simp [l])
      simpa [D, l, Function.comp_def] using hf.tendsto_slope_zero.comp he
  let coord := fun i => (b.coord i).toContinuousLinearMap
  let R := fun i => ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F (coord i)
  have hsum : Measurable (fun p : A × E =>
      ∑ i, R i (fderiv ℝ (f p.1) p.2 (b i))) :=
    Finset.measurable_sum _ fun i _ => (R i).continuous.measurable.comp (hcoord (b i))
  convert hsum using 1
  funext p
  ext x
  change _ = ContinuousLinearMap.apply ℝ F x (∑ i, R i (fderiv ℝ (f p.1) p.2 (b i)))
  rw [map_sum]
  change fderiv ℝ (f p.1) p.2 x = ∑ i, b.repr x i • fderiv ℝ (f p.1) p.2 (b i)
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum]
  simp only [map_smul]

/-- Measurability of a pair kernel is preserved by the first-velocity
partial derivative when all of its velocity slices are differentiable. -/
theorem mthree_measurable_first_velocity
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {p : Phase → Phase → F} (hm : Measurable (Function.uncurry p))
    (hd : ∀ x j, Differentiable ℝ (fun v : Pos => p (x,v) j)) :
    Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => p (q.1.1,v) q.2) q.1.2) := by
  let f := fun (a : Pos × Phase) (v : Pos) => p (a.1,v) a.2
  have hf : Measurable (Function.uncurry f) :=
    hm.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)
  exact (mthree_measurable_fderiv hf (fun a => hd a.1 a.2)).comp
    ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

/-- The same measurability statement for the second velocity. -/
theorem mthree_measurable_second_velocity
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {p : Phase → Phase → F} (hm : Measurable (Function.uncurry p))
    (hd : ∀ x i, Differentiable ℝ (fun v : Pos => p i (x,v))) :
    Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => p q.1 (q.2.1,v)) q.2.2) := by
  exact (mthree_measurable_first_velocity (p := fun i j => p j i)
    (hm.comp measurable_swap) hd).comp measurable_swap

end RieszChaos.ProofsB
