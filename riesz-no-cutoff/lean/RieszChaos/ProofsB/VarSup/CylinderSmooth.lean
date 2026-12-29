module

public import RieszChaos.ProofsB.VarSup.CylinderOrder
public import RieszChaos.ProofsB.VarSup.CylinderTilt
public import RieszChaos.ProofsB.VarSup.CylinderMoments
public import RieszChaos.ProofsB.VarSup.CylinderParticle
public import RieszChaos.ProofsB.VarSup.ProjectionTest

/-! # Gaussian test laws under the endpoint likelihood (TeX 677–708) -/

@[expose] public section

namespace RieszChaos.ProofsB
open MeasureTheory Filter ProbabilityTheory
open scoped Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} (P : VarSupExperiment hf)
    {d : ℕ}

theorem varSup_cylinder_field_meas (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (t : processTimeInterval T) : letI := P.W.mΩ; Measurable (P.field a t) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i => P.W.isonormal.measurable_coord _)

/-- Clipping positive tests gives an upper bound. Probability mass
one on both sides turns the bound into equality. -/
theorem varSup_cylinder_smooth (h : P.Joint) (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (t : processTimeInterval T) :
    letI := P.W.mΩ
    (P.tilt t).map (P.field a t) = multivariateGaussian 0 (varSupTestGram a) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := (varSup_cylinder_tilt P t).2.2.2
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  let : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) :=
    fun n => isProbabilityMeasure_initialProductLaw_of_base hf n
  let : CompactSpace (processTimeInterval T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hfld := varSup_cylinder_field_meas P a t
  have hprob : IsProbabilityMeasure ((P.tilt t).map (P.field a t)) :=
    ⟨by rw [Measure.map_apply hfld MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply varSup_cylinder_order
  intro H hH
  obtain ⟨hi, he⟩ := varSup_cylinder_integral P t (P.field a t) hfld H
  rw [integral_map hfld.aemeasurable H.continuous.aestronglyMeasurable, ← he]
  apply varSup_cylinder_cut_le hi (fun z => mul_nonneg (Real.exp_pos _).le (hH _))
  intro K hK
  obtain ⟨X, Y, hXY, hX, hY⟩ := h a
  have htest := varSup_projection_single hXY (fun _ => t) t tendsto_const_nhds H hH hK
  have heq : (∫ z, min (Real.exp (-P.logL t z) * H (P.field a t z)) K ∂P.W.μ) =
      ∫ z, min (Real.exp (-(Y z t).2) * H (WithLp.toLp 2 (Y z t).1)) K ∂P.W.μ := by
    refine integral_congr_ae ?_
    filter_upwards [hY t] with z hz
    rw [hz.1, hz.2]
  rw [heq]
  obtain ⟨ha2,h0,hcov⟩ := varSup_cylinder_moments a
  have hfull := varSup_fraction_full_pullback hf P.D (fun _ => t)
    (fun _ => t.2) _ (varSup_vec_measurable a) ha2 h0 _ hcov tendsto_id H
  refine le_of_tendsto_of_tendsto htest hfull (Eventually.of_forall fun n => ?_)
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (varSup_cylinder_particle P a t n H K)
  filter_upwards [hX n t] with z hz
  rw [hz.1, hz.2]

end RieszChaos.ProofsB
