module

public import RieszChaos.ProofsB.ZeroSub.ZsbSkeleton
public import RieszChaos.ProofsB.VarSup.CylinderData
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Common data for the two-endpoint comparison (TeX 158–162, 677–731) -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology InnerProduct InnerProductSpace

/-- Data already quantified in the process theorem, with no limit assumption. -/
structure ZstExperiment {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f)) where
  S : (n : ℕ) → ℝ → Config n → Config n
  hS : ∀ n, IsRieszParticleFlow α (S n)
  D : LinearisedData α T f
  W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))
  back : ∀ n (t : processTimeInterval T),
    MeasurePreserving (backwardCharacteristic D.Φ t) (vlasovMeasure (F n) t)
      (vlasovMeasure (F n) 0)
  res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T, HasSpectralResolution (A_t D.Ufam t)

namespace ZstExperiment
variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {H : ZsbFamily α T f F (rieszField α f)} (P : ZstExperiment hf H)

noncomputable def logL (t : processTimeInterval T) (z : P.W.Ω) : ℝ :=
  letI := P.W.mΩ
  1 / 2 * secondChaos (P.res t (mem_profileTimeInterval_of_mem_processTimeInterval t.2))
    P.W.W P.W.μ z + m (A_t P.D.Ufam t)

noncomputable def tilt (t : processTimeInterval T) : @Measure P.W.Ω P.W.mΩ :=
  letI := P.W.mΩ
  P.W.μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-P.logL t z)))

noncomputable def Y (t : processTimeInterval T) (x : Lp ℝ 2 (vlasovMeasure f 0)) (z : P.W.Ω) : ℝ :=
  P.W.W (((P.D.Ufam t 0)†) x) z

noncomputable def field {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (t : processTimeInterval T) (z : P.W.Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => P.Y t (a i).x z)

noncomputable def sample {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (t : processTimeInterval T) {n : ℕ} (z : Config n) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt n)⁻¹ • ∑ i, varSupVec a (backwardCharacteristic P.D.Φ t (P.S n t z i))

/-- The part of the joint path theorem used below, specialized to
time-independent tests. -/
def Joint : Prop :=
  letI := P.W.mΩ
  letI := P.W.prob
  letI : ∀ n, IsProbabilityMeasure (initialProductLaw (F n 0) n) :=
    fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
  ∀ {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0)),
  ∃ (X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin d → ℝ) × ℝ))
    (Y : P.W.Ω → C(processTimeInterval T, (Fin d → ℝ) × ℝ)),
    TendstoInDistribution X atTop Y (fun n => initialProductLaw (F n 0) n) P.W.μ ∧
    (∀ n (t : processTimeInterval T), ∀ᵐ z ∂initialProductLaw (F n 0) n,
      WithLp.toLp 2 (X n z t).1 = P.sample a t z ∧
      (X n z t).2 = pathLogRatio (P.S n) (F n) (F n 0) t z) ∧
    (∀ t : processTimeInterval T, ∀ᵐ z ∂P.W.μ,
      WithLp.toLp 2 (Y z t).1 = P.field a t z ∧ (Y z t).2 = P.logL t z)

end ZstExperiment

/-- A smooth bounded centred spatial test gives a time-independent process test. -/
noncomputable def zstProcessTest {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (a : VarSupTest (vlasovMeasure f 0)) : ProcessTest f T := by
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) := hf.isProbabilityMeasure_vlasovMeasure_zero
  have hzero (t : ℝ) : timeDerivOn T (fun _ => a.g) t = fun _ => 0 := by
    funext z
    simp [timeDerivOn]
  refine {
    toFun := fun _ => a.g
    toLp := fun _ => a.x
    ae_eq_toLp := fun _ _ => MemLp.coeFn_toLp a.mem
    zero_average := ?_
    contDiff := (a.smooth.comp contDiff_snd).contDiffOn
    bound_value := by
      obtain ⟨C, hC, hb⟩ := a.bound
      exact ⟨C, hC, fun _ _ z => (hb z).1⟩
    bound_spatial_deriv := by
      obtain ⟨C, hC, hb⟩ := a.bound
      exact ⟨C, hC, fun _ _ z => (hb z).2⟩
    contDiff_time_deriv := ?_
    bound_time_deriv := ⟨0, le_rfl, by simp [hzero]⟩
    bound_time_deriv_spatial := ⟨0, le_rfl, by simp [hzero]⟩ }
  · intro t ht
    rw [integralCLM₂_apply, VarSupTest.x, integral_congr_ae (MemLp.coeFn_toLp a.mem)]
    exact a.mean
  · intro t ht
    rw [hzero]
    exact contDiff_const

/-- The Euclidean vector of process field values equals the cylinder sample. -/
theorem zst_cylinder_sample {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    {hf : FlatProfile α T f} {H : ZsbFamily α T f F (rieszField α f)}
    (P : ZstExperiment hf H) {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (t : processTimeInterval T) {n : ℕ} (z : Config n) :
    WithLp.toLp 2 (fun i => processFieldAt P.D (P.S n) t ((zstProcessTest hf (a i)).toFun t) z) =
      P.sample a t z := by
  have hnorm : (n : ℝ) ^ (-(2 : ℝ)⁻¹) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), Real.sqrt_eq_rpow, one_div]
  apply (WithLp.equiv 2 (Fin d → ℝ)).injective
  funext i
  simp [processFieldAt, pulledBackEmpiricalField_eq_sum, zstProcessTest, hnorm,
    ZstExperiment.sample, varSupVec, WithLp.equiv, Finset.sum_apply, smul_eq_mul]

/-- Projection cylinders are obtained by specializing the joint limit to constant tests. -/
theorem zst_experiment_of_joint {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (S : (N : ℕ) → ℝ → Config N → Config N) (hS : ∀ N, IsRieszParticleFlow α (S N))
    (D : LinearisedData α T f) (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (hback : ∀ n (t : processTimeInterval T),
      MeasurePreserving (backwardCharacteristic D.Φ t) (vlasovMeasure (F n) t)
        (vlasovMeasure (F n) 0))
    (hj : ZsbJoint hf H S hS D W) :
    ∃ res : ∀ t : ℝ, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t),
      (⟨S, hS, D, W, hback, res⟩ : ZstExperiment hf H).Joint := by
  obtain ⟨res, hj⟩ := hj
  let P : ZstExperiment hf H := ⟨S, hS, D, W, hback, res⟩
  refine ⟨res, ?_⟩
  change P.Joint
  letI := W.mΩ
  letI := W.prob
  letI : ∀ N, IsProbabilityMeasure (initialProductLaw (F N 0) N) :=
    fun N => zz_init_prob (H.prob N 0 (zov_zero_mem H.hT)) N
  intro d a
  let φ : Fin d → ProcessTest f T := fun i => zstProcessTest hf (a i)
  obtain ⟨L⟩ := exists_zeroEmpiricalLimitModel D W φ
  obtain ⟨X, Y, hXY, hx₁, hx₂, _, hy⟩ := hj φ L
  refine ⟨X, Y, hXY, ?_, ?_⟩
  · intro n t
    have hfree : ∀ᵐ z ∂initialProductLaw (F n 0) n, IsCollisionFree z := by
      rw [ae_iff]
      refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero
        (H.meas n 0 (zov_zero_mem H.hT)))
      intro z hz
      by_contra hn
      exact hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr hn)
    filter_upwards [hfree] with z hz
    refine ⟨?_, hx₂ n z hz t⟩
    rw [hx₁, zeroEmpiricalPath, processFieldPath_eq_of_collisionFree hf.hT D (S n) (hS n) φ hz]
    exact zst_cylinder_sample P a t z
  · intro t
    filter_upwards [hy t] with ω hω
    rw [hω]
    exact ⟨rfl, rfl⟩

#print axioms zstProcessTest
#print axioms zst_cylinder_sample
#print axioms zst_experiment_of_joint

end RieszChaos.ProofsB
