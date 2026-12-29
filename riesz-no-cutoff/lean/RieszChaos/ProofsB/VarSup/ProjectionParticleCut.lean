module

public import RieszChaos.ProofsB.VarSup.CylinderData
public import RieszChaos.ProofsB.VarSup.ProjectionParticle
public import RieszChaos.ProofsB.VarSup.ProjectionCut

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

namespace RieszChaos.ProofsB

/-- The shifted marginal TV error is bounded using the clipped cylinder overlap. -/
theorem varSup_projection_particle_cut {α T : ℝ} {f : ℝ → Phase → ℝ}
    {hf : BaseProfile α T f} (P : VarSupExperiment hf)
    {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (s t : processTimeInterval T) (n k : ℕ) (hk : k ≤ n)
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (hH : ∀ x, 0 ≤ H x) {K : ℝ} (hK : 0 < K) :
    let M (l : ℕ) := (initialProductLaw (f 0) l).map
      (fun z => (Real.sqrt n)⁻¹ • ∑ i, varSupVec a (z i))
    |tvDistPaper (marginalLaw (P.S n) (f s) (t-s) k hk) (productLaw f t k) -
      ∫ u, max ((∫ v, H (u+v) ∂M (n-k)) - 1) 0 ∂M k| ≤
      1 + (∫ z, H z ∂M n) -
        2 * ∫ z : Config n,
          min (min (Real.exp (-pathLogRatio (P.S n) f (f 0) s z))
            (Real.exp (-pathLogRatio (P.S n) f (f 0) t z) * H (P.sample a t z))) K
          ∂initialProductLaw (f 0) n := by
  intro M
  let μ := initialProductLaw (f 0) n
  let L (u : processTimeInterval T) (z : Config n) :=
    Real.exp (-pathLogRatio (P.S n) f (f 0) u z)
  let R (z : Config n) := L t z * H (P.sample a t z)
  have hL (u : processTimeInterval T) : Measurable (L u) :=
    Real.measurable_exp.comp (varSup_projection_log hf (P.hS n)
      (mem_profileTimeInterval_of_mem_processTimeInterval u.2)).neg
  have hprob : IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (L s z))) :=
    (varSup_projection_flow hf P.D (P.hS n)
      (mem_profileTimeInterval_of_mem_processTimeInterval s.2) t k hk).1
  have hmass := hprob.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hmass
  have hLi : Integrable (L s) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (hL s).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp (by rw [hmass]; exact ENNReal.one_ne_top)
  have hsamp : Measurable (P.sample a t (n := n)) := by
    have ha := varSup_vec_measurable a
    have hb := (P.D.frame.pushes_measure_backward t
      (mem_profileTimeInterval_of_mem_processTimeInterval t.2)).measurable
    have hS := (P.hS n).measurable t
    have hsum : Measurable (fun z : Config n =>
        ∑ i : Fin n, varSupVec a (backwardCharacteristic P.D.Φ t (P.S n t z i))) :=
      Finset.measurable_sum _ fun i _ => ha.comp (hb.comp ((measurable_pi_apply i).comp hS))
    exact hsum.const_smul (Real.sqrt n)⁻¹
  have hR : Measurable R := (hL t).mul (H.continuous.measurable.comp hsamp)
  have hclip := varSup_projection_overlap hLi hR.aemeasurable
    (fun _ => (Real.exp_pos _).le) (fun z => mul_nonneg (Real.exp_pos _).le (hH _)) hK
  have hmain := varSup_projection_particle hf P.D (P.hS n) s.2 t.2 k hk
    (varSupVec a) (varSup_vec_measurable a) H
  change
    |tvDistPaper (marginalLaw (P.S n) (f s) (t-s) k hk) (productLaw f t k) -
      ∫ u, max ((∫ v, H (u+v) ∂M (n-k)) - 1) 0 ∂M k| ≤
      1 + (∫ z, H z ∂M n) - 2 * ∫ z, min (L s z) (R z) ∂μ at hmain
  exact hmain.trans (by linarith [hclip])

end RieszChaos.ProofsB
