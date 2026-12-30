module

public import RieszChaos.ProofsB.ZeroSub.ZstGaussianBasics
public import RieszChaos.ProofsB.ZeroSub.ZstFraction
public import RieszChaos.ProofsB.ZeroSub.ZstFlow
public import RieszChaos.ProofsB.VarSup.CylinderSmooth

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB

section

/-- The truncated likelihood-weighted cylinder integral is bounded above by
the cylinder integral under the product law. -/
theorem zst_cylinder_particle {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)}
    (P : ZstExperiment hf HF) {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (t : processTimeInterval T) (n : ℕ)
    (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) (K : ℝ) :
    (∫ z : Config n, min (Real.exp (-pathLogRatio (P.S n) (F n) (F n 0) t z) *
      H (P.sample a t z)) K ∂initialProductLaw (F n 0) n) ≤
    ∫ z : Config n, H ((Real.sqrt n)⁻¹ •
      ∑ i, varSupVec a (backwardCharacteristic P.D.Φ t (z i))) ∂productLaw (F n) t n := by
  let μ := initialProductLaw (F n 0) n
  let L (z : Config n) := Real.exp (-pathLogRatio (P.S n) (F n) (F n 0) t z)
  let w (z : Config n) := ENNReal.ofReal (L z)
  let G := μ.withDensity w
  let X (z : Config n) := (Real.sqrt n)⁻¹ •
    ∑ i, varSupVec a (backwardCharacteristic P.D.Φ t (z i))
  let B (z : Config n) := H (X (P.S n t z))
  have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  have hrow : ZsbRow T (F n) n :=
    ⟨hf.hT, HF.meas n, fun hn => (HF.trans n hn).positive, HF.prob n⟩
  let _ : IsProbabilityMeasure μ := hrow.initial
  let _ : IsProbabilityMeasure G :=
    (zst_projection_flow hrow (P.hS n) ht t 0 (Nat.zero_le n)).1
  have hw : AEMeasurable w μ :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (zst_projection_log hrow (P.hS n) ht).neg)
      |>.aemeasurable
  have hwfin (z : Config n) : w z < ∞ := ENNReal.ofReal_lt_top
  have hback : Measurable (backwardCharacteristic P.D.Φ t) :=
    (P.D.frame.pushes_measure_backward t ht).measurable
  have hX : Measurable X := by
    have ha := varSup_vec_measurable a
    dsimp [X]
    fun_prop
  have hHX : Measurable (fun z => H (X z)) := H.continuous.measurable.comp hX
  have hB : Measurable B := hHX.comp ((P.hS n).measurable t)
  have hi : Integrable B G :=
    (integrable_const ‖H‖).mono' hB.aestronglyMeasurable
      (Eventually.of_forall fun z => H.norm_coe_le_norm (X (P.S n t z)))
  have he (z : Config n) : (w z).toReal • B z = L z * B z := by
    change (ENNReal.ofReal (L z)).toReal • B z = L z * B z
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have hprod : Integrable (fun z => L z * B z) μ := by
    simpa only [he] using
      (integrable_withDensity_iff_integrable_smul₀' hw (Eventually.of_forall hwfin)).mp hi
  have hweight : (∫ z, B z ∂G) = ∫ z, L z * B z ∂μ := by
    simpa only [he] using
      (integral_withDensity_eq_integral_toReal_smul₀ hw (Eventually.of_forall hwfin) B)
  have hmap : G.map (P.S n t) = productLaw (F n) t n := zsb_likelihood_law hrow (P.hS n) ht
  have hInt : (∫ z, H (X z) ∂productLaw (F n) t n) = ∫ z, B z ∂G := by
    rw [← hmap, integral_map ((P.hS n).measurable t).aemeasurable hHX.aestronglyMeasurable]
  change (∫ z, min (L z * B z) K ∂μ) ≤ ∫ z, H (X z) ∂productLaw (F n) t n
  rw [hInt, hweight]
  exact integral_mono (hprod.inf (integrable_const K)) hprod (fun z => min_le_left _ _)

end

section

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)} (P : ZstExperiment hf HF)
    {d : ℕ}

theorem zst_cylinder_field_meas (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (t : processTimeInterval T) : letI := P.W.mΩ; Measurable (P.field a t) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i => P.W.isonormal.measurable_coord _)

/-- Clipping positive tests gives an upper bound. Probability mass
one on both sides turns the bound into equality. -/
theorem zst_cylinder_smooth (h : P.Joint) (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (t : processTimeInterval T) :
    letI := P.W.mΩ
    (P.tilt t).map (P.field a t) = multivariateGaussian 0 (varSupTestGram a) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := (zst_cylinder_tilt P t).2.2.2
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) := hf.isProbabilityMeasure_vlasovMeasure_zero
  let : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
    fun n => zz_init_prob (HF.prob n 0 (zov_zero_mem HF.hT)) n
  let : CompactSpace (processTimeInterval T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hfld := zst_cylinder_field_meas P a t
  have hprob : IsProbabilityMeasure ((P.tilt t).map (P.field a t)) :=
    ⟨by rw [Measure.map_apply hfld MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  apply varSup_cylinder_order
  intro H hH
  obtain ⟨hi, he⟩ := zst_cylinder_integral P t (P.field a t) hfld H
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
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (div_self (by exact_mod_cast (Nat.ne_of_gt (Nat.succ_le_iff.mp hn)))).symm
  have hclt := (zst_fraction_cylinder hf HF a tendsto_id hratio (fun _ => le_rfl) H).2
  have hfull : Tendsto (fun n : ℕ => ∫ z : Config n, H ((Real.sqrt n)⁻¹ •
      ∑ i, varSupVec a (backwardCharacteristic P.D.Φ t (z i))) ∂productLaw (F n) t n)
      atTop (𝓝 (∫ z, H z ∂multivariateGaussian 0 (varSupTestGram a))) := by
    refine hclt.congr' (Eventually.of_forall fun n => ?_)
    let U (z : Config n) := (Real.sqrt n)⁻¹ • ∑ i, varSupVec a (z i)
    have hU : Measurable U := by
      have := varSup_vec_measurable a
      unfold U
      fun_prop
    haveI := zer_oneParticle_isProb _ (HF.prob n 0 (zov_zero_mem HF.hT))
    have hb : MeasurePreserving (fun (z : Config n) i => backwardCharacteristic P.D.Φ t (z i))
        (productLaw (F n) t n) (initialProductLaw (F n 0) n) :=
      measurePreserving_pi _ _ fun _ => P.back n t
    change (∫ z, H z ∂(initialProductLaw (F n 0) n).map U) = _
    rw [integral_map hU.aemeasurable H.continuous.aestronglyMeasurable, ← hb.map_eq,
      integral_map hb.measurable.aemeasurable]
    exact (H.continuous.measurable.comp hU).aestronglyMeasurable
  refine le_of_tendsto_of_tendsto htest hfull (Eventually.of_forall fun n => ?_)
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (zst_cylinder_particle P a t n H K)
  filter_upwards [hX n t] with z hz
  rw [hz.1, hz.2]

end

#print axioms zst_cylinder_particle
#print axioms zst_cylinder_field_meas
#print axioms zst_cylinder_smooth

end RieszChaos.ProofsB
