module

public import RieszChaos.ProofsB.VarSup.OverlapFTC
public import RieszChaos.ProofsB.EcSFlowMod
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Measurability of the derivative along a family of good paths -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped Topology

/-- Only require measurability at fixed times. Continuity along good
paths supplies joint measurability, and difference quotients do the same
for the derivative on the open time interval. -/
theorem varSup_overlap_version {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (hT : 0 < T) {A : Set Ω} (hA : MeasurableSet A)
    (F G : ℝ → Ω → ℝ) (hm : ∀ r ∈ Icc 0 T, Measurable (F r))
    (hc : ∀ z ∈ A, ContinuousOn (fun r => F r z) (Icc 0 T))
    (hd : ∀ z ∈ A, ∀ r ∈ Ioo 0 T, HasDerivAt (fun u => F u z) (G r z) r) :
    ∃ H : ℝ → Ω → ℝ, Measurable (Function.uncurry H) ∧
      ∀ z ∈ A, ∀ r ∈ Ioo 0 T, H r z = G r z := by
  classical
  let b (r : ℝ) := min (max r 0) T
  have hb : Continuous b := (continuous_id.max continuous_const).min continuous_const
  have hmem (r : ℝ) : b r ∈ Icc 0 T :=
    ⟨le_min (le_max_right _ _) hT.le,min_le_right _ _⟩
  let X (r : ℝ) (z : Ω) := if z ∈ A then F (b r) z else 0
  have hX : Measurable (Function.uncurry X) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro z
      by_cases hz : z ∈ A
      · simp only [X, ite_eq_left hz]
        exact (hc z hz).comp_continuous hb hmem
      · simp only [X, ite_eq_right hz]
        exact continuous_const
    · intro r
      exact Measurable.ite hA (hm _ (hmem r)) measurable_const
  have hder (z : Ω) (hz : z ∈ A) (r : ℝ) (hr : r ∈ Ioo 0 T) :
      HasDerivAt (fun u => X u z) (G r z) r := by
    apply (hd z hz r hr).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with u hu
    simp only [X, ite_eq_left hz, b, max_eq_left hu.1.le, min_eq_left hu.2.le]
  let E : Set (ℝ × Ω) := Ioo 0 T ×ˢ A
  have hE : MeasurableSet E := measurableSet_Ioo.prod hA
  let H (r : ℝ) (z : Ω) := if (r,z) ∈ E then G r z else 0
  refine ⟨H,?_,fun z hz r hr => ite_eq_left (show (r,z) ∈ E from ⟨hr,hz⟩)⟩
  let a (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ha : Tendsto a atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
    exact Eventually.of_forall fun n => show a n ≠ 0 by unfold a; positivity
  let D (n : ℕ) (p : ℝ × Ω) :=
    if p ∈ E then (a n)⁻¹ • (X (p.1 + a n) p.2 - X p.1 p.2) else 0
  have hD (n : ℕ) : Measurable (D n) := by
    have hm : Measurable (fun p : ℝ × Ω => X (p.1 + a n) p.2) :=
      hX.comp ((measurable_fst.add_const (a n)).prodMk measurable_snd)
    refine Measurable.ite hE ?_ measurable_const
    exact (measurable_const (a := (a n)⁻¹)).mul (hm.sub hX)
  apply measurable_of_tendsto_metrizable hD
  apply tendsto_pi_nhds.mpr
  rintro ⟨r,z⟩
  by_cases hp : (r,z) ∈ E
  · simp only [D, ite_eq_left hp, Function.uncurry_apply_pair, H]
    exact (hder z hp.2 r hp.1).tendsto_slope_zero.comp ha
  · simp only [D, ite_eq_right hp, Function.uncurry_apply_pair, H]
    exact tendsto_const_nhds

end RieszChaos.ProofsB
