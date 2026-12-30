module
public import RieszChaos.ProofsB.InfoData.TransportIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- Integrated continuous majorant for a derivative, without
requiring continuity of the derivative itself. -/
theorem w1_affinity_ftc_majorant (a b : ℝ) (hab : a≤b) (F G : ℝ→ℝ)
    (hF : ContinuousOn F (Icc a b)) (hG : Continuous G)
    (hn : ∀ t∈Icc a b,0≤G t)
    (hd : ∀ t∈Ioo a b,∃ d : ℝ,HasDerivAt F d t ∧ |d|≤G t) :
    ENNReal.ofReal |F b-F a|≤∫⁻ t in Icc a b,ENNReal.ofReal (G t) := by
  let H := fun u=>∫ t in a..u,G t
  have hH (u : ℝ) : HasDerivAt H (G u) u :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable a u)
      hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hHd : Differentiable ℝ H := fun u=>(hH u).differentiableAt
  have hHc : Continuous H := hHd.continuous
  have hA : MonotoneOn (H-F) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hHc.continuousOn.sub hF)
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d,hdd,_⟩ := hd t ht
      exact ((hH t).sub hdd).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d,hdd,hb⟩ := hd t ht
      rw [((hH t).sub hdd).deriv]
      linarith [le_abs_self d]
  have hB : MonotoneOn (H+F) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hHc.continuousOn.add hF)
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d,hdd,_⟩ := hd t ht
      exact ((hH t).add hdd).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d,hdd,hb⟩ := hd t ht
      rw [((hH t).add hdd).deriv]
      linarith [neg_le_abs d]
  have ha : a∈Icc a b := ⟨le_rfl,hab⟩
  have hb : b∈Icc a b := ⟨hab,le_rfl⟩
  have HA := hA ha hb hab
  have HB := hB ha hb hab
  have hHa : H a=0 := by simp [H]
  change H a-F a≤H b-F b at HA
  change H a+F a≤H b+F b at HB
  have hdiff : |F b-F a|≤H b := (abs_le).2 ⟨by linarith,by linarith⟩
  refine (ENNReal.ofReal_le_ofReal hdiff).trans ?_
  dsimp [H]
  rw [intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal (hG.intervalIntegrable a b).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht=>hn t (Ioc_subset_Icc_self ht))]
  exact lintegral_mono_set Ioc_subset_Icc_self

end RieszChaos.ProofsB
