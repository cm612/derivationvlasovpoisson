module

public import RieszChaos.ProofsB.ZeroSub.ZscPath
public import RieszChaos.ProofsB.ZeroSub.ZscScalar
public import RieszChaos.ProofsB.VarSup.ProcessRemove

/-! # Joint paths and removal of the stop under varying product laws -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}

noncomputable def zsc_sample (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (S : ∀ n : ℕ, ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (D : LinearisedData α T f) {m : ℕ} (φ : Fin m → ProcessTest f T)
    (n : ℕ) (z : Config n) : C(processTimeInterval T, (Fin m → ℝ) × ℝ) :=
  (zeroEmpiricalPath hf.hT D (S n) (hS n) φ z).prodMk (zsc_log_path H (hS n) z)

theorem zsc_sample_measurable (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f))
    (S : ∀ n : ℕ, ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (D : LinearisedData α T f) {m : ℕ} (φ : Fin m → ProcessTest f T)
    (n : ℕ) : Measurable (zsc_sample hf H S hS D φ n) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((ContinuousMap.measurable_eval t).comp
    (zsb_field_measurable hf.hT D (S n) (hS n) φ)).prodMk
    ((ContinuousMap.measurable_eval t).comp (zsc_log_path_measurable H (hS n)))

theorem zsc_joint_of_stopped (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f))
    (S : ∀ n : ℕ, ℝ → Config n → Config n) (hS : ∀ n, IsRieszParticleFlow α (S n))
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t))
    (hmod : ZscCovarianceModulus D)
    (hm : ∀ {m : ℕ} (φ : Fin m → ProcessTest f T),
      VarSupStoppedModulus Prod.snd (fun n => initialProductLaw (F n 0) n)
        (zsc_sample hf H S hS D φ))
    (hg : letI := W.mΩ
      letI := W.prob
      letI : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
        fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
      ∀ {m : ℕ} (φ : Fin m → ProcessTest f T)
        (Y : W.Ω → C(processTimeInterval T, (Fin m → ℝ) × ℝ)),
        (∀ t : processTimeInterval T, ∀ᵐ ω ∂W.μ, Y ω t = processLimitAt D W res φ ω t) →
        VarSupStoppedGrid Prod.snd (fun n => initialProductLaw (F n 0) n) W.μ
          (zsc_sample hf H S hS D φ) Y) :
    ZsbJoint hf H S hS D W := by
  let _ := W.mΩ
  let _ := W.prob
  let _ : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
    fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
  refine ⟨res, ?_⟩
  intro m φ L
  obtain ⟨U, hUmeas, hUae⟩ := zsc_scalar_limit hf.hT D W res hmod
  let Y (ω : W.Ω) := (L.path ω).prodMk (U ω)
  have hYmeas : Measurable Y := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact ((ContinuousMap.measurable_eval t).comp L.measurable).prodMk
      ((ContinuousMap.measurable_eval t).comp hUmeas)
  have hYae (t : processTimeInterval T) :
      ∀ᵐ ω ∂W.μ, Y ω t = processLimitAt D W res φ ω t := by
    filter_upwards [L.ae_eq t, hUae t] with ω h₁ h₂
    exact Prod.ext h₁ h₂
  have hLip : LipschitzWith 1 (Prod.snd : (Fin m → ℝ) × ℝ → ℝ) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [Prod.dist_eq, NNReal.coe_one, one_mul] using
      (le_max_right (dist a.1 b.1) (dist a.2 b.2))
  exact ⟨zsc_sample hf H S hS D φ, Y,
    (varSup_process_remove hf.hT hLip (hm φ) (hg φ Y hYae)
      (fun n => (zsc_sample_measurable hf H S hS D φ n).aemeasurable)
      hYmeas.aemeasurable).1,
    fun _ _ _ => rfl,
    fun n _ hz t => zsc_log_path_eval H (hS n) hz t,
    Eventually.of_forall fun _ _ => rfl, hYae⟩

#print axioms zsc_sample
#print axioms zsc_sample_measurable
#print axioms zsc_joint_of_stopped

end RieszChaos.ProofsB
