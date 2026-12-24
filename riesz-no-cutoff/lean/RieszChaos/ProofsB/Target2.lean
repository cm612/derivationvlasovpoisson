module

public import RieszChaos.ProofsB.T2Kernel
public import RieszChaos.ProofsB.Target1
public import RieszChaos.ProofsB.TailLocalization

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

noncomputable section

/-- Measurability, probability and spatial-marginal bound for the
one-particle reference density, uniformly in `ref` (with the mixture branch
using `IsReferenceMixtureDensity W M`). -/
lemma m4_ref_q_data {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {N : ℕ} (hN : 2 ≤ N)
    {ref : PathLossReference} {W : Phase → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hWc : ref = .mixture → IsReferenceMixtureDensity W M)
    {Cρ : ℝ} (hCρ0 : 0 ≤ Cρ)
    (hρb : ∀ y : Pos, 0 ≤ spatialDensity f s y ∧ spatialDensity f s y ≤ Cρ) :
    let q := referenceOneParticleDensity f W N ref s
    Measurable q ∧ IsProbabilityMeasure (oneParticleMeasure q) ∧
      (∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤
        ENNReal.ofReal (Cρ + M)) := by
  intro q
  have hfmeas : Measurable (f s) := (hbase.contDiff_two s hs).continuous.measurable
  have hfnn : ∀ z : Phase, 0 ≤ f s z := fun z => (hbase.positive s hs z).le
  have hfprob : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    isProbabilityMeasure_oneParticleMeasure_of_pathLossProfile hbase hs
  cases ref with
  | gaussian =>
      have hq : q = f s := rfl
      refine ⟨by rw [hq]; exact hfmeas, ?_, ?_⟩
      · rw [hq]; exact hfprob
      · intro x
        rw [hq]
        have h := lintegral_velocity_fs_le hbase hs hρb x
        exact h.trans (ENNReal.ofReal_le_ofReal (by linarith))
  | mixture =>
      have hWm : IsReferenceMixtureDensity W M := hWc rfl
      have hq : q = fun z : Phase =>
          (1 - (N : ℝ)⁻¹) * f s z + (N : ℝ)⁻¹ * W z := by
        funext z
        rw [show q = referenceOneParticleDensity f W N .mixture s from rfl,
          referenceOneParticleDensity_mixture]
      refine ⟨?_, ?_, ?_⟩
      · rw [hq]
        exact (measurable_const.mul hfmeas).add (measurable_const.mul hWm.continuous.measurable)
      · change IsProbabilityMeasure (referenceOneParticleMeasure f W N .mixture s)
        exact isProbabilityMeasure_referenceOneParticleMeasure_mixture hfprob hfmeas hfnn hWm
      · intro x
        -- direct use of the already-verified reference marginal estimate
        exact lintegral_velocity_reference_le hbase hs hN hWc hCρ0 hρb hM0 x


/-- Means of the sharp-truncated pair kernel `m2HR` against the Gaussian
one-particle measure are `O(A r0)`. -/
lemma m4_HR_means_fs {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ r0 : ℝ, 0 < r0 → r0 ≤ 1 →
          (∀ z : Phase,
              |∫ z' : Phase, m2HR f Φ r0 s a z z' ∂(vlasovMeasure f s)| ≤ C * A * r0) ∧
          (∀ z' : Phase,
              |∫ z : Phase, m2HR f Φ r0 s a z z' ∂(vlasovMeasure f s)| ≤ C * A * r0) := by
  obtain ⟨Cρ, hCρ0, hρ⟩ := pl_spatialDensity_bound hbase
  obtain ⟨Cd, hCd0, hCd⟩ := m2HR_sub_m10H_abs_bound hbase hframe
  obtain ⟨χ, hχ⟩ := exists_smoothCutoff
  let K : ℝ := Cd * (4 * Real.pi * Cρ)
  have hK0 : 0 ≤ K := by
    have : 0 ≤ 4 * Real.pi * Cρ := by positivity
    positivity
  refine ⟨K, hK0, fun s hs a A hA r0 hr0 hr01 => ?_⟩
  have hqmeas : Measurable (f s) := (hbase.contDiff_two s hs).continuous.measurable
  have hρs : ∀ y : Pos, 0 ≤ spatialDensity f s y ∧ spatialDensity f s y ≤ Cρ :=
    fun y => hρ s hs y
  haveI : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
    isProbabilityMeasure_oneParticleMeasure_of_pathLossProfile hbase hs
  have hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (f s (x, v))) ≤
      ENNReal.ofReal Cρ := fun x => lintegral_velocity_fs_le hbase hs hρs x
  have hA0 : 0 ≤ A := hA.1
  have hsep := m10_H_separatelyCentred hbase hframe hs hA
  have hHRmeas := m2HR_uncurry_measurable hbase hframe hs hA r0
  have hHmeas := m10H_uncurry_measurable hbase hframe hs hA
  constructor
  · intro z
    have hHRint : Integrable (fun z' : Phase => m2HR f Φ r0 s a z z')
        (vlasovMeasure f s) :=
      m2HR_integrable_second hbase hframe hs hA hχ hr0 hr01 (hCρ0) hqmeas hmarg z
    have hKsubInt : Integrable (fun z' : Phase =>
        ‖m2Ktr r0 (position z - position z') - rieszKernel 2 (position z - position z')‖)
        (vlasovMeasure f s) := by
      change Integrable (fun z' : Phase =>
        ‖m2Ktr r0 (position z - position z') - rieszKernel 2 (position z - position z')‖)
        (oneParticleMeasure (f s))
      exact (integral_m2Ktr_sub_le_oneParticle_le hqmeas hr0 hCρ0 hmarg (position z)).1
    have hdiffInt : Integrable (fun z' : Phase =>
        m2HR f Φ r0 s a z z' - m10H f Φ s a z z') (vlasovMeasure f s) := by
      have hmajor : Integrable (fun z' : Phase =>
          Cd * A * ‖m2Ktr r0 (position z - position z') -
            rieszKernel 2 (position z - position z')‖) (vlasovMeasure f s) :=
        hKsubInt.const_mul (Cd * A)
      have hmeas : AEStronglyMeasurable (fun z' : Phase =>
          m2HR f Φ r0 s a z z' - m10H f Φ s a z z') (vlasovMeasure f s) := by
        have hpair : Measurable fun z' : Phase => (z, z') :=
          (measurable_const (a := z)).prodMk measurable_id
        have h1 : Measurable (fun z' : Phase => m2HR f Φ r0 s a z z') := by
          have h := hHRmeas.comp hpair
          simpa [Function.comp_def, Function.uncurry] using h
        have h2 : Measurable (fun z' : Phase => m10H f Φ s a z z') := by
          have h := hHmeas.comp hpair
          simpa [Function.comp_def, Function.uncurry] using h
        exact (h1.sub h2).aestronglyMeasurable
      refine Integrable.mono' hmajor hmeas (Eventually.of_forall fun z' => ?_)
      rw [Real.norm_eq_abs]
      exact hCd s hs a A hA r0 z z'
    have hHR_eq : (∫ z' : Phase, m2HR f Φ r0 s a z z' ∂(vlasovMeasure f s)) =
        ∫ z' : Phase, (m2HR f Φ r0 s a z z' - m10H f Φ s a z z')
          ∂(vlasovMeasure f s) := by
      have hsub := integral_sub hHRint hdiffInt
      have h0 := hsep.1 z
      have hzero : (∫ z' : Phase,
          (m2HR f Φ r0 s a z z' - (m2HR f Φ r0 s a z z' - m10H f Φ s a z z'))
          ∂(vlasovMeasure f s)) = 0 := by
        refine h0 ▸ ?_
        congr 1
        funext z'
        ring
      have heq : (∫ z' : Phase, m2HR f Φ r0 s a z z' ∂(vlasovMeasure f s)) -
          ∫ z' : Phase, (m2HR f Φ r0 s a z z' - m10H f Φ s a z z')
            ∂(vlasovMeasure f s) = 0 := by
        rw [← hsub]
        exact hzero
      exact sub_eq_zero.mp heq
    rw [hHR_eq]
    calc |∫ z' : Phase, (m2HR f Φ r0 s a z z' - m10H f Φ s a z z')
          ∂(vlasovMeasure f s)|
        ≤ ∫ z' : Phase, ‖m2HR f Φ r0 s a z z' - m10H f Φ s a z z'‖
            ∂(vlasovMeasure f s) := by
          have h := norm_integral_le_integral_norm (μ := vlasovMeasure f s)
            (f := fun z' : Phase => m2HR f Φ r0 s a z z' - m10H f Φ s a z z')
          simpa [Real.norm_eq_abs] using h
      _ ≤ ∫ z' : Phase, Cd * A *
            ‖m2Ktr r0 (position z - position z') -
              rieszKernel 2 (position z - position z')‖ ∂(vlasovMeasure f s) := by
          refine integral_mono hdiffInt.norm (hKsubInt.const_mul (Cd * A)) fun z' => ?_
          exact hCd s hs a A hA r0 z z'
      _ = Cd * A * (∫ z' : Phase,
            ‖m2Ktr r0 (position z - position z') -
              rieszKernel 2 (position z - position z')‖ ∂(vlasovMeasure f s)) := by
          rw [integral_const_mul]
      _ ≤ Cd * A * (4 * Real.pi * Cρ * r0) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCd0 hA0)
          exact (integral_m2Ktr_sub_le_oneParticle_le hqmeas hr0 hCρ0 hmarg (position z)).2
      _ = K * A * r0 := by dsimp [K]; ring
  · intro z'
    have hHRint : Integrable (fun z : Phase => m2HR f Φ r0 s a z z')
        (vlasovMeasure f s) :=
      m2HR_integrable_first hbase hframe hs hA hχ hr0 hr01 hCρ0 hqmeas hmarg z'
    have hKsubInt : Integrable (fun z : Phase =>
        ‖m2Ktr r0 (position z' - position z) - rieszKernel 2 (position z' - position z)‖)
        (vlasovMeasure f s) := by
      change Integrable (fun z : Phase =>
        ‖m2Ktr r0 (position z' - position z) - rieszKernel 2 (position z' - position z)‖)
        (oneParticleMeasure (f s))
      exact (integral_m2Ktr_sub_le_oneParticle_le hqmeas hr0 hCρ0 hmarg (position z')).1
    have hdiffInt : Integrable (fun z : Phase =>
        m2HR f Φ r0 s a z z' - m10H f Φ s a z z') (vlasovMeasure f s) := by
      have hmajor : Integrable (fun z : Phase =>
          Cd * A * ‖m2Ktr r0 (position z' - position z) -
            rieszKernel 2 (position z' - position z)‖) (vlasovMeasure f s) :=
        hKsubInt.const_mul (Cd * A)
      have hmeas : AEStronglyMeasurable (fun z : Phase =>
          m2HR f Φ r0 s a z z' - m10H f Φ s a z z') (vlasovMeasure f s) := by
        have hpair : Measurable fun z : Phase => (z, z') :=
          measurable_id.prodMk (measurable_const (a := z'))
        have h1 : Measurable (fun z : Phase => m2HR f Φ r0 s a z z') := by
          have h := hHRmeas.comp hpair
          simpa [Function.comp_def, Function.uncurry] using h
        have h2 : Measurable (fun z : Phase => m10H f Φ s a z z') := by
          have h := hHmeas.comp hpair
          simpa [Function.comp_def, Function.uncurry] using h
        exact (h1.sub h2).aestronglyMeasurable
      refine Integrable.mono' hmajor hmeas (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, ← m2Ktr_sub_norm_symm r0 (position z' - position z)]
      have harg : -(position z' - position z) = position z - position z' := by abel
      rw [harg]
      exact hCd s hs a A hA r0 z z'
    have hHR_eq : (∫ z : Phase, m2HR f Φ r0 s a z z' ∂(vlasovMeasure f s)) =
        ∫ z : Phase, (m2HR f Φ r0 s a z z' - m10H f Φ s a z z')
          ∂(vlasovMeasure f s) := by
      have hsub := integral_sub hHRint hdiffInt
      have h0 := hsep.2 z'
      have hzero : (∫ z : Phase,
          (m2HR f Φ r0 s a z z' - (m2HR f Φ r0 s a z z' - m10H f Φ s a z z'))
          ∂(vlasovMeasure f s)) = 0 := by
        refine h0 ▸ ?_
        congr 1
        funext z
        ring
      have heq : (∫ z : Phase, m2HR f Φ r0 s a z z' ∂(vlasovMeasure f s)) -
          ∫ z : Phase, (m2HR f Φ r0 s a z z' - m10H f Φ s a z z')
            ∂(vlasovMeasure f s) = 0 := by
        rw [← hsub]
        exact hzero
      exact sub_eq_zero.mp heq
    rw [hHR_eq]
    calc |∫ z : Phase, (m2HR f Φ r0 s a z z' - m10H f Φ s a z z')
          ∂(vlasovMeasure f s)|
        ≤ ∫ z : Phase, ‖m2HR f Φ r0 s a z z' - m10H f Φ s a z z'‖
            ∂(vlasovMeasure f s) := by
          have h := norm_integral_le_integral_norm (μ := vlasovMeasure f s)
            (f := fun z : Phase => m2HR f Φ r0 s a z z' - m10H f Φ s a z z')
          simpa [Real.norm_eq_abs] using h
      _ ≤ ∫ z : Phase, Cd * A *
            ‖m2Ktr r0 (position z' - position z) -
              rieszKernel 2 (position z' - position z)‖ ∂(vlasovMeasure f s) := by
          refine integral_mono (μ := vlasovMeasure f s)
            (f := fun z : Phase => ‖m2HR f Φ r0 s a z z' - m10H f Φ s a z z'‖)
            (g := fun z : Phase => Cd * A *
              ‖m2Ktr r0 (position z' - position z) - rieszKernel 2 (position z' - position z)‖)
            hdiffInt.norm (hKsubInt.const_mul (Cd * A)) fun z => ?_
          have hle := hCd s hs a A hA r0 z z'
          have hsym : ‖m2Ktr r0 (position z - position z') -
              rieszKernel 2 (position z - position z')‖ =
              ‖m2Ktr r0 (position z' - position z) -
                rieszKernel 2 (position z' - position z)‖ := by
            simpa [neg_sub] using (m2Ktr_sub_norm_symm r0 (position z' - position z))
          rw [hsym] at hle
          exact hle
      _ = Cd * A * (∫ z : Phase,
            ‖m2Ktr r0 (position z' - position z) -
              rieszKernel 2 (position z' - position z)‖ ∂(vlasovMeasure f s)) := by
          rw [integral_const_mul]
      _ ≤ Cd * A * (4 * Real.pi * Cρ * r0) := by
          exact mul_le_mul_of_nonneg_left
            (integral_m2Ktr_sub_le_oneParticle_le hqmeas hr0 hCρ0 hmarg (position z')).2
            (mul_nonneg hCd0 hA0)
      _ = K * A * r0 := by dsimp [K]; ring

/-- Means of the sharp-truncated pair kernel `m2HR` against an arbitrary
reference mixture density `W` with spatial marginal `≤ M` are bounded by
`C A (1 + M log(2/r0))`. -/
lemma m4_HR_means_W {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ r0 : ℝ, 0 < r0 → r0 ≤ 1 →
          ∀ (W : Phase → ℝ) (M : ℝ), 0 ≤ M → IsReferenceMixtureDensity W M →
            (∀ z : Phase,
              |∫ z' : Phase, m2HR f Φ r0 s a z z' ∂(oneParticleMeasure W)| ≤
                C * A * (1 + M * Real.log (2 / r0))) ∧
            (∀ z' : Phase,
              |∫ z : Phase, m2HR f Φ r0 s a z z' ∂(oneParticleMeasure W)| ≤
                C * A * (1 + M * Real.log (2 / r0))) := by
  obtain ⟨C0, hC00, hC0b⟩ := m2HR_abs_bound_Ktr hbase hframe
  obtain ⟨χ, hχ⟩ := exists_smoothCutoff
  let C : ℝ := (4 * Real.pi + 3) * C0
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun s hs a A hA r0 hr0 hr01 W M hM0 hW => ?_⟩
  have hqmeas : Measurable W := hW.continuous.measurable
  haveI : IsProbabilityMeasure (oneParticleMeasure W) := hW.probability
  have hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (W (x, v))) ≤
      ENNReal.ofReal M := fun x => lintegral_velocity_W_le hW x
  have hA0 : 0 ≤ A := hA.1
  have hlog0 : 0 ≤ Real.log (2 / r0) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hr0]
    linarith
  have hHRmeas := m2HR_uncurry_measurable hbase hframe hs hA r0
  constructor
  · intro z
    have hHRint : Integrable (fun z' : Phase => m2HR f Φ r0 s a z z')
        (oneParticleMeasure W) :=
      m2HR_integrable_second hbase hframe hs hA hχ hr0 hr01 hM0 hqmeas hmarg z
    have hKint : Integrable (fun z' : Phase => ‖m2Ktr r0 (position z - position z')‖)
        (oneParticleMeasure W) :=
      (integral_m2Ktr_norm_oneParticle_le hqmeas hχ hr0 hr01 hM0 hmarg (position z)).1
    have hmajor : Integrable (fun z' : Phase =>
        C0 * A * (1 + ‖m2Ktr r0 (position z - position z')‖)) (oneParticleMeasure W) :=
      ((integrable_const (μ := oneParticleMeasure W) (1 : ℝ)).add hKint).const_mul (C0 * A)
    have hint_le : (∫ z' : Phase, ‖m2HR f Φ r0 s a z z'‖ ∂(oneParticleMeasure W)) ≤
        ∫ z' : Phase, (C0 * A * (1 + ‖m2Ktr r0 (position z - position z')‖))
          ∂(oneParticleMeasure W) := by
      refine integral_mono (μ := oneParticleMeasure W)
        (f := fun z' : Phase => ‖m2HR f Φ r0 s a z z'‖)
        (g := fun z' : Phase => C0 * A * (1 + ‖m2Ktr r0 (position z - position z')‖))
        hHRint.norm hmajor fun z' => ?_
      have hb := hC0b s hs a A hA r0 z z'
      simpa [Real.norm_eq_abs] using hb
    have hval : (∫ z' : Phase, (C0 * A * (1 + ‖m2Ktr r0 (position z - position z')‖))
          ∂(oneParticleMeasure W)) =
        C0 * A * (1 + ∫ z' : Phase, ‖m2Ktr r0 (position z - position z')‖
          ∂(oneParticleMeasure W)) := by
      rw [integral_const_mul]
      congr 1
      rw [integral_add (integrable_const (μ := oneParticleMeasure W) (1 : ℝ)) hKint]
      simp
    have hKle := (integral_m2Ktr_norm_oneParticle_le hqmeas hχ hr0 hr01 hM0 hmarg (position z)).2
    calc |∫ z' : Phase, m2HR f Φ r0 s a z z' ∂(oneParticleMeasure W)|
        ≤ ∫ z' : Phase, ‖m2HR f Φ r0 s a z z'‖ ∂(oneParticleMeasure W) := by
          have h := norm_integral_le_integral_norm (μ := oneParticleMeasure W)
            (f := fun z' : Phase => m2HR f Φ r0 s a z z')
          simpa [Real.norm_eq_abs] using h
      _ ≤ _ := hint_le
      _ = C0 * A * (1 + ∫ z' : Phase, ‖m2Ktr r0 (position z - position z')‖
            ∂(oneParticleMeasure W)) := hval
      _ ≤ C0 * A * (1 + (2 + M * (4 * Real.pi * Real.log (2 / r0)))) := by
          gcongr
      _ ≤ C * A * (1 + M * Real.log (2 / r0)) := by
          have hL0 : 0 ≤ M * Real.log (2 / r0) := mul_nonneg hM0 hlog0
          have hCA0 : 0 ≤ C0 * A := mul_nonneg hC00 hA0
          have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
          have hcoef : C0 * A * (1 + (2 + M * (4 * Real.pi * Real.log (2 / r0)))) ≤
              ((4 * Real.pi + 3) * C0) * A * (1 + M * Real.log (2 / r0)) := by
            nlinarith [hL0, hCA0, mul_nonneg hCA0 hL0, hpi0]
          calc C0 * A * (1 + (2 + M * (4 * Real.pi * Real.log (2 / r0))))
              ≤ ((4 * Real.pi + 3) * C0) * A * (1 + M * Real.log (2 / r0)) := hcoef
            _ = C * A * (1 + M * Real.log (2 / r0)) := rfl
  · intro z'
    have hHRint : Integrable (fun z : Phase => m2HR f Φ r0 s a z z')
        (oneParticleMeasure W) :=
      m2HR_integrable_first hbase hframe hs hA hχ hr0 hr01 hM0 hqmeas hmarg z'
    have hKint : Integrable (fun z : Phase => ‖m2Ktr r0 (position z' - position z)‖)
        (oneParticleMeasure W) :=
      (integral_m2Ktr_norm_oneParticle_le hqmeas hχ hr0 hr01 hM0 hmarg (position z')).1
    have hmajor : Integrable (fun z : Phase =>
        C0 * A * (1 + ‖m2Ktr r0 (position z' - position z)‖)) (oneParticleMeasure W) :=
      ((integrable_const (μ := oneParticleMeasure W) (1 : ℝ)).add hKint).const_mul (C0 * A)
    have hint_le : (∫ z : Phase, ‖m2HR f Φ r0 s a z z'‖ ∂(oneParticleMeasure W)) ≤
        ∫ z : Phase, (C0 * A * (1 + ‖m2Ktr r0 (position z' - position z)‖))
          ∂(oneParticleMeasure W) := by
      refine integral_mono (μ := oneParticleMeasure W)
        (f := fun z : Phase => ‖m2HR f Φ r0 s a z z'‖)
        (g := fun z : Phase => C0 * A * (1 + ‖m2Ktr r0 (position z' - position z)‖))
        hHRint.norm hmajor fun z => ?_
      have hb := hC0b s hs a A hA r0 z z'
      have hsym : ‖m2Ktr r0 (position z - position z')‖ =
          ‖m2Ktr r0 (position z' - position z)‖ :=
        m2Ktr_norm_symm r0 (position z) (position z')
      simpa [Real.norm_eq_abs, hsym] using hb
    have hval : (∫ z : Phase, (C0 * A * (1 + ‖m2Ktr r0 (position z' - position z)‖))
          ∂(oneParticleMeasure W)) =
        C0 * A * (1 + ∫ z : Phase, ‖m2Ktr r0 (position z' - position z)‖
          ∂(oneParticleMeasure W)) := by
      rw [integral_const_mul]
      congr 1
      rw [integral_add (integrable_const (μ := oneParticleMeasure W) (1 : ℝ)) hKint]
      simp
    have hKle := (integral_m2Ktr_norm_oneParticle_le hqmeas hχ hr0 hr01 hM0 hmarg (position z')).2
    calc |∫ z : Phase, m2HR f Φ r0 s a z z' ∂(oneParticleMeasure W)|
        ≤ ∫ z : Phase, ‖m2HR f Φ r0 s a z z'‖ ∂(oneParticleMeasure W) := by
          have h := norm_integral_le_integral_norm (μ := oneParticleMeasure W)
            (f := fun z : Phase => m2HR f Φ r0 s a z z')
          simpa [Real.norm_eq_abs] using h
      _ ≤ _ := hint_le
      _ = C0 * A * (1 + ∫ z : Phase, ‖m2Ktr r0 (position z' - position z)‖
            ∂(oneParticleMeasure W)) := hval
      _ ≤ C0 * A * (1 + (2 + M * (4 * Real.pi * Real.log (2 / r0)))) := by
          gcongr
      _ ≤ C * A * (1 + M * Real.log (2 / r0)) := by
          have hL0 : 0 ≤ M * Real.log (2 / r0) := mul_nonneg hM0 hlog0
          have hCA0 : 0 ≤ C0 * A := mul_nonneg hC00 hA0
          have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
          have hcoef : C0 * A * (1 + (2 + M * (4 * Real.pi * Real.log (2 / r0)))) ≤
              ((4 * Real.pi + 3) * C0) * A * (1 + M * Real.log (2 / r0)) := by
            nlinarith [hL0, hCA0, mul_nonneg hCA0 hL0, hpi0]
          calc C0 * A * (1 + (2 + M * (4 * Real.pi * Real.log (2 / r0))))
              ≤ ((4 * Real.pi + 3) * C0) * A * (1 + M * Real.log (2 / r0)) := hcoef
            _ = C * A * (1 + M * Real.log (2 / r0)) := rfl

/-- Reference-law means of `m2HR`: uniformly in the reference law (Gaussian
or mixture), each one-variable mean is bounded by
`C A (r0 + (1 + M log(2/r0))/N)`. -/
lemma m4_HR_means_ref {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ r0 : ℝ, 0 < r0 → r0 ≤ 1 →
          ∀ (N : ℕ), 2 ≤ N →
            ∀ (ref : PathLossReference) (W : Phase → ℝ) (M : ℝ), 0 < M →
              (ref = .mixture → IsReferenceMixtureDensity W M) →
                let q := referenceOneParticleDensity f W N ref s
                (∀ z : Phase,
                  |∫ z' : Phase, m2HR f Φ r0 s a z z' ∂(oneParticleMeasure q)| ≤
                    C * A * (r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ))) ∧
                (∀ z' : Phase,
                  |∫ z : Phase, m2HR f Φ r0 s a z z' ∂(oneParticleMeasure q)| ≤
                    C * A * (r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ))) := by
  obtain ⟨Cfs, hCfs0, hCfs⟩ := m4_HR_means_fs hbase hframe
  obtain ⟨CW, hCW0, hCW⟩ := m4_HR_means_W hbase hframe
  obtain ⟨Cρ, hCρ0, hρ⟩ := pl_spatialDensity_bound hbase
  obtain ⟨χ, hχ⟩ := exists_smoothCutoff
  let C : ℝ := max Cfs CW
  have hC0 : 0 ≤ C := le_trans hCfs0 (le_max_left _ _)
  refine ⟨C, hC0, fun s hs a A hA r0 hr0 hr01 N hN ref W M hMpos hWc => ?_⟩
  have hM0 : 0 ≤ M := le_of_lt hMpos
  have hA0 : 0 ≤ A := hA.1
  have hρs : ∀ y : Pos, 0 ≤ spatialDensity f s y ∧ spatialDensity f s y ≤ Cρ :=
    fun y => hρ s hs y
  have hlog0 : 0 ≤ Real.log (2 / r0) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hr0]
    linarith
  have hL0 : 0 ≤ 1 + M * Real.log (2 / r0) := by
    have := mul_nonneg hM0 hlog0
    linarith
  have hCfs_le : Cfs ≤ C := le_max_left _ _
  have hCW_le : CW ≤ C := le_max_right _ _
  intro q
  cases ref with
  | gaussian =>
      have hq : q = f s := rfl
      have hμ : oneParticleMeasure q = vlasovMeasure f s := rfl
      constructor
      · intro z
        have h := (hCfs s hs a A hA r0 hr0 hr01).1 z
        rw [hμ]
        have hnonneg : 0 ≤ (1 + M * Real.log (2 / r0)) / (N : ℝ) := by positivity
        calc |∫ z' : Phase, m2HR f Φ r0 s a z z' ∂(vlasovMeasure f s)|
            ≤ Cfs * A * r0 := h
          _ ≤ C * A * (r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ)) := by
              have h1 : Cfs * A * r0 ≤ C * A * r0 := by
                have := mul_le_mul_of_nonneg_right hCfs_le hA0
                exact mul_le_mul_of_nonneg_right this hr0.le
              have h2 : 0 ≤ C * A * ((1 + M * Real.log (2 / r0)) / (N : ℝ)) := by positivity
              nlinarith [mul_nonneg hA0 hC0, h1, h2]
      · intro z'
        have h := (hCfs s hs a A hA r0 hr0 hr01).2 z'
        rw [hμ]
        have hnonneg : 0 ≤ (1 + M * Real.log (2 / r0)) / (N : ℝ) := by positivity
        calc |∫ z : Phase, m2HR f Φ r0 s a z z' ∂(vlasovMeasure f s)|
            ≤ Cfs * A * r0 := h
          _ ≤ C * A * (r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ)) := by
              have h1 : Cfs * A * r0 ≤ C * A * r0 := by
                have := mul_le_mul_of_nonneg_right hCfs_le hA0
                exact mul_le_mul_of_nonneg_right this hr0.le
              have h2 : 0 ≤ C * A * ((1 + M * Real.log (2 / r0)) / (N : ℝ)) := by positivity
              nlinarith [mul_nonneg hA0 hC0, h1, h2]
  | mixture =>
      have hWm : IsReferenceMixtureDensity W M := hWc rfl
      let cf : ℝ := 1 - (N : ℝ)⁻¹
      let cw : ℝ := (N : ℝ)⁻¹
      have hcf0 : 0 ≤ cf := one_sub_inv_natCast_nonneg N
      have hcw0 : 0 ≤ cw := inv_natCast_nonneg N
      have hfmeas : Measurable (f s) := (hbase.contDiff_two s hs).continuous.measurable
      have hfnn : ∀ y : Phase, 0 ≤ f s y := fun y => (hbase.positive s hs y).le
      have hqeq : q = fun y : Phase => cf * f s y + cw * W y := by
        funext y
        rw [show q = referenceOneParticleDensity f W N .mixture s from rfl,
          referenceOneParticleDensity_mixture]
      have hmeq : oneParticleMeasure q =
          ENNReal.ofReal cf • oneParticleMeasure (f s) +
            ENNReal.ofReal cw • oneParticleMeasure W := by
        rw [hqeq]
        exact oneParticleMeasure_add_smul hfmeas hWm.continuous.measurable hcf0 hcw0 hfnn hWm.nonneg
      have hI_prob : IsProbabilityMeasure (oneParticleMeasure (f s)) :=
        isProbabilityMeasure_oneParticleMeasure_of_pathLossProfile hbase hs
      have hmarg_f : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (f s (x, v))) ≤
          ENNReal.ofReal Cρ := fun x => lintegral_velocity_fs_le hbase hs hρs x
      have hmarg_W : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (W (x, v))) ≤
          ENNReal.ofReal M := fun x => lintegral_velocity_W_le hWm x
      have hprob_f : IsProbabilityMeasure (oneParticleMeasure (f s)) := hI_prob
      have hprob_W : IsProbabilityMeasure (oneParticleMeasure W) := hWm.probability
      constructor
      · intro z
        let g : Phase → ℝ := fun z' => m2HR f Φ r0 s a z z'
        have hgf : Integrable g (oneParticleMeasure (f s)) := by
          haveI := hprob_f
          exact m2HR_integrable_second hbase hframe hs hA hχ hr0 hr01 hCρ0 hfmeas hmarg_f z
        have hgw : Integrable g (oneParticleMeasure W) := by
          haveI := hprob_W
          exact m2HR_integrable_second hbase hframe hs hA hχ hr0 hr01 hM0 hWm.continuous.measurable hmarg_W z
        have hsmulf : Integrable g (ENNReal.ofReal cf • oneParticleMeasure (f s)) :=
          hgf.smul_measure (by simp)
        have hsmulw : Integrable g (ENNReal.ofReal cw • oneParticleMeasure W) :=
          hgw.smul_measure (by simp)
        have hInt_q : (∫ z' : Phase, g z' ∂(oneParticleMeasure q)) =
            cf * (∫ z' : Phase, g z' ∂(oneParticleMeasure (f s))) +
              cw * (∫ z' : Phase, g z' ∂(oneParticleMeasure W)) := by
          rw [hmeq]
          rw [integral_add_measure hsmulf hsmulw]
          rw [integral_smul_measure, integral_smul_measure]
          simp [ENNReal.toReal_ofReal hcf0, ENNReal.toReal_ofReal hcw0, smul_eq_mul]
        rw [hInt_q]
        have hbf := (hCfs s hs a A hA r0 hr0 hr01).1 z
        have hbf' : |∫ z' : Phase, g z' ∂(oneParticleMeasure (f s))| ≤ Cfs * A * r0 := by
          change |∫ z' : Phase, g z' ∂(vlasovMeasure f s)| ≤ Cfs * A * r0
          simpa [g] using hbf
        have hbw := (hCW s hs a A hA r0 hr0 hr01 W M hM0 hWm).1 z
        have hcf1 : cf ≤ 1 := by
          dsimp [cf]
          have : 0 ≤ (N : ℝ)⁻¹ := inv_natCast_nonneg N
          linarith
        have hcwN : cw = 1 / (N : ℝ) := by dsimp [cw]; rw [one_div]
        calc |cf * (∫ z' : Phase, g z' ∂(oneParticleMeasure (f s))) +
                cw * (∫ z' : Phase, g z' ∂(oneParticleMeasure W))|
            ≤ |cf * (∫ z' : Phase, g z' ∂(oneParticleMeasure (f s)))| +
                |cw * (∫ z' : Phase, g z' ∂(oneParticleMeasure W))| := abs_add_le _ _
          _ = cf * |∫ z' : Phase, g z' ∂(oneParticleMeasure (f s))| +
                cw * |∫ z' : Phase, g z' ∂(oneParticleMeasure W)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hcf0, abs_of_nonneg hcw0]
          _ ≤ cf * (Cfs * A * r0) + cw * (CW * A * (1 + M * Real.log (2 / r0))) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul_of_nonneg_left hbf' hcf0
              · exact mul_le_mul_of_nonneg_left (by simpa [g] using hbw) hcw0
          _ ≤ C * A * (r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ)) := by
              have h1 : cf * (Cfs * A * r0) ≤ C * A * r0 := by
                have hcfCfs : cf * Cfs ≤ C := by
                  calc cf * Cfs ≤ 1 * Cfs := by
                        exact mul_le_mul_of_nonneg_right hcf1 hCfs0
                    _ = Cfs := one_mul _
                    _ ≤ C := hCfs_le
                calc cf * (Cfs * A * r0) = (cf * Cfs) * A * r0 := by ring
                  _ ≤ C * A * r0 := by
                        refine mul_le_mul_of_nonneg_right ?_ hr0.le
                        exact mul_le_mul_of_nonneg_right hcfCfs hA0
              have h2 : cw * (CW * A * (1 + M * Real.log (2 / r0))) ≤
                  C * A * ((1 + M * Real.log (2 / r0)) / (N : ℝ)) := by
                have hcwCW : cw * CW ≤ C / (N : ℝ) := by
                  calc cw * CW = (1 / (N : ℝ)) * CW := by rw [hcwN]
                    _ = CW / (N : ℝ) := by ring
                    _ ≤ C / (N : ℝ) := by
                          exact div_le_div_of_nonneg_right hCW_le (by positivity)
                calc cw * (CW * A * (1 + M * Real.log (2 / r0)))
                    = (cw * CW) * A * (1 + M * Real.log (2 / r0)) := by ring
                  _ ≤ (C / (N : ℝ)) * A * (1 + M * Real.log (2 / r0)) := by
                        refine mul_le_mul_of_nonneg_right ?_ hL0
                        exact mul_le_mul_of_nonneg_right hcwCW hA0
                  _ = C * A * ((1 + M * Real.log (2 / r0)) / (N : ℝ)) := by ring
              nlinarith [h1, h2]
      · intro z'
        let g : Phase → ℝ := fun z => m2HR f Φ r0 s a z z'
        have hgf : Integrable g (oneParticleMeasure (f s)) := by
          haveI := hprob_f
          exact m2HR_integrable_first hbase hframe hs hA hχ hr0 hr01 hCρ0 hfmeas hmarg_f z'
        have hgw : Integrable g (oneParticleMeasure W) := by
          haveI := hprob_W
          exact m2HR_integrable_first hbase hframe hs hA hχ hr0 hr01 hM0 hWm.continuous.measurable hmarg_W z'
        have hsmulf : Integrable g (ENNReal.ofReal cf • oneParticleMeasure (f s)) :=
          hgf.smul_measure (by simp)
        have hsmulw : Integrable g (ENNReal.ofReal cw • oneParticleMeasure W) :=
          hgw.smul_measure (by simp)
        have hInt_q : (∫ z : Phase, g z ∂(oneParticleMeasure q)) =
            cf * (∫ z : Phase, g z ∂(oneParticleMeasure (f s))) +
              cw * (∫ z : Phase, g z ∂(oneParticleMeasure W)) := by
          rw [hmeq]
          rw [integral_add_measure hsmulf hsmulw]
          rw [integral_smul_measure, integral_smul_measure]
          simp [ENNReal.toReal_ofReal hcf0, ENNReal.toReal_ofReal hcw0, smul_eq_mul]
        rw [hInt_q]
        have hbf := (hCfs s hs a A hA r0 hr0 hr01).2 z'
        have hbf' : |∫ z : Phase, g z ∂(oneParticleMeasure (f s))| ≤ Cfs * A * r0 := by
          change |∫ z : Phase, g z ∂(vlasovMeasure f s)| ≤ Cfs * A * r0
          simpa [g] using hbf
        have hbw := (hCW s hs a A hA r0 hr0 hr01 W M hM0 hWm).2 z'
        have hcf1 : cf ≤ 1 := by
          dsimp [cf]
          have : 0 ≤ (N : ℝ)⁻¹ := inv_natCast_nonneg N
          linarith
        have hcwN : cw = 1 / (N : ℝ) := by dsimp [cw]; rw [one_div]
        calc |cf * (∫ z : Phase, g z ∂(oneParticleMeasure (f s))) +
                cw * (∫ z : Phase, g z ∂(oneParticleMeasure W))|
            ≤ |cf * (∫ z : Phase, g z ∂(oneParticleMeasure (f s)))| +
                |cw * (∫ z : Phase, g z ∂(oneParticleMeasure W))| := abs_add_le _ _
          _ = cf * |∫ z : Phase, g z ∂(oneParticleMeasure (f s))| +
                cw * |∫ z : Phase, g z ∂(oneParticleMeasure W)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hcf0, abs_of_nonneg hcw0]
          _ ≤ cf * (Cfs * A * r0) + cw * (CW * A * (1 + M * Real.log (2 / r0))) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul_of_nonneg_left hbf' hcf0
              · exact mul_le_mul_of_nonneg_left (by simpa [g] using hbw) hcw0
          _ ≤ C * A * (r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ)) := by
              have h1 : cf * (Cfs * A * r0) ≤ C * A * r0 := by
                have hcfCfs : cf * Cfs ≤ C := by
                  calc cf * Cfs ≤ 1 * Cfs := by
                        exact mul_le_mul_of_nonneg_right hcf1 hCfs0
                    _ = Cfs := one_mul _
                    _ ≤ C := hCfs_le
                calc cf * (Cfs * A * r0) = (cf * Cfs) * A * r0 := by ring
                  _ ≤ C * A * r0 := by
                        refine mul_le_mul_of_nonneg_right ?_ hr0.le
                        exact mul_le_mul_of_nonneg_right hcfCfs hA0
              have h2 : cw * (CW * A * (1 + M * Real.log (2 / r0))) ≤
                  C * A * ((1 + M * Real.log (2 / r0)) / (N : ℝ)) := by
                have hcwCW : cw * CW ≤ C / (N : ℝ) := by
                  calc cw * CW = (1 / (N : ℝ)) * CW := by rw [hcwN]
                    _ = CW / (N : ℝ) := by ring
                    _ ≤ C / (N : ℝ) := by
                          exact div_le_div_of_nonneg_right hCW_le (by positivity)
                calc cw * (CW * A * (1 + M * Real.log (2 / r0)))
                    = (cw * CW) * A * (1 + M * Real.log (2 / r0)) := by ring
                  _ ≤ (C / (N : ℝ)) * A * (1 + M * Real.log (2 / r0)) := by
                        refine mul_le_mul_of_nonneg_right ?_ hL0
                        exact mul_le_mul_of_nonneg_right hcwCW hA0
                  _ = C * A * ((1 + M * Real.log (2 / r0)) / (N : ℝ)) := by ring
              nlinarith [h1, h2]

/-- The sharp-truncated pair kernel re-centred with respect to a one-particle
probability law `μ_q`. -/
noncomputable def m4HRc (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (r0 : ℝ) (s : ℝ) (a : ℝ → Phase → ℝ) (q : Phase → ℝ) (z z' : Phase) : ℝ :=
  m2HR f Φ r0 s a z z'
    - (∫ w : Phase, m2HR f Φ r0 s a z w ∂(oneParticleMeasure q))
    - (∫ w : Phase, m2HR f Φ r0 s a w z' ∂(oneParticleMeasure q))
    + (∫ w : Phase, (∫ v : Phase, m2HR f Φ r0 s a w v
        ∂(oneParticleMeasure q)) ∂(oneParticleMeasure q))

lemma m4HRc_separatelyCentred {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {a : ℝ → Phase → ℝ} {A : ℝ} (hA : IsCbOneBound (a s) A)
    {q : Phase → ℝ} (hq : Measurable q)
    [IsProbabilityMeasure (oneParticleMeasure q)]
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r0 M : ℝ} (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hM0 : 0 ≤ M)
    (hmarg : ∀ x : Pos, (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal M) :
    IsSeparatelyCentredKernel (oneParticleMeasure q)
      (m4HRc f Φ r0 s a q) := by
  let μ := oneParticleMeasure q
  have hHR32 := (m2HR_rpow_integrable_integral_le hbase hframe hs hA hq hχ hr0 hr01 hM0 hmarg).1
  have hHRmeas : Measurable (Function.uncurry (m2HR f Φ r0 s a)) :=
    m2HR_uncurry_measurable hbase hframe hs hA r0
  have hHR_int_prod : Integrable (fun p : Phase × Phase => m2HR f Φ r0 s a p.1 p.2) (μ.prod μ) := by
    have hmajor : Integrable (fun p : Phase × Phase =>
        (1 : ℝ) + |m2HR f Φ r0 s a p.1 p.2| ^ ((3 : ℝ) / 2)) (μ.prod μ) :=
      (integrable_const (μ := μ.prod μ) (1 : ℝ)).add hHR32
    refine Integrable.mono' hmajor hHRmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    have h := real_le_one_add_rpow_three_half (norm_nonneg (m2HR f Φ r0 s a p.1 p.2))
    simpa [Real.norm_eq_abs] using h
  have hmean2_int : Integrable (fun z : Phase =>
      ∫ z' : Phase, m2HR f Φ r0 s a z z' ∂μ) μ :=
    hHR_int_prod.integral_prod_left
  have hmean1_int : Integrable (fun z' : Phase =>
      ∫ z : Phase, m2HR f Φ r0 s a z z' ∂μ) μ :=
    hHR_int_prod.integral_prod_right
  let mean2 : Phase → ℝ := fun z => ∫ z' : Phase, m2HR f Φ r0 s a z z' ∂μ
  let mean1 : Phase → ℝ := fun z' => ∫ z : Phase, m2HR f Φ r0 s a z z' ∂μ
  let bar : ℝ := ∫ w : Phase, mean2 w ∂μ
  have hswap : (∫ z : Phase, ∫ z' : Phase, m2HR f Φ r0 s a z z' ∂μ ∂μ) =
      ∫ z' : Phase, ∫ z : Phase, m2HR f Φ r0 s a z z' ∂μ ∂μ :=
    integral_integral_swap hHR_int_prod
  have hbar_mean1 : (∫ z' : Phase, mean1 z' ∂μ) = bar := by
    dsimp [mean1, bar, mean2]
    rw [← hswap]
  have hμuniv : μ.real Set.univ = 1 := by simp [μ]
  constructor
  · intro z
    have hsec : Integrable (fun z' : Phase => m2HR f Φ r0 s a z z') μ :=
      m2HR_integrable_second hbase hframe hs hA hχ hr0 hr01 hM0 hq hmarg z
    have hsec_sub : Integrable (fun z' : Phase =>
        m2HR f Φ r0 s a z z' - mean2 z) μ := hsec.sub (integrable_const (μ := μ) _)
    have hsec_sub2 : Integrable (fun z' : Phase =>
        (m2HR f Φ r0 s a z z' - mean2 z) - mean1 z') μ :=
      hsec_sub.sub hmean1_int
    have hint : (∫ z' : Phase, m4HRc f Φ r0 s a q z z' ∂μ) =
        (∫ z' : Phase, m2HR f Φ r0 s a z z' ∂μ) - mean2 z * 1 -
          (∫ z' : Phase, mean1 z' ∂μ) + bar * 1 := by
      dsimp [m4HRc]
      change (∫ z' : Phase,
        (((m2HR f Φ r0 s a z z' - mean2 z) - mean1 z') + bar) ∂μ) = _
      rw [integral_add hsec_sub2 (integrable_const (μ := μ) bar)]
      rw [integral_sub hsec_sub hmean1_int]
      rw [integral_sub hsec (integrable_const (μ := μ) (mean2 z))]
      rw [integral_const, integral_const]
      simp [μ]
      ring
    rw [hint, hbar_mean1]
    dsimp [mean2]
    ring
  · intro z'
    have hsec : Integrable (fun z : Phase => m2HR f Φ r0 s a z z') μ :=
      m2HR_integrable_first hbase hframe hs hA hχ hr0 hr01 hM0 hq hmarg z'
    have hsec_sub : Integrable (fun z : Phase =>
        m2HR f Φ r0 s a z z' - mean2 z) μ := hsec.sub hmean2_int
    have hsec_sub2 : Integrable (fun z : Phase =>
        (m2HR f Φ r0 s a z z' - mean2 z) - mean1 z') μ :=
      hsec_sub.sub (integrable_const (μ := μ) _)
    have hint : (∫ z : Phase, m4HRc f Φ r0 s a q z z' ∂μ) =
        (∫ z : Phase, m2HR f Φ r0 s a z z' ∂μ) -
          (∫ z : Phase, mean2 z ∂μ) - mean1 z' * 1 + bar * 1 := by
      dsimp [m4HRc]
      change (∫ z : Phase,
        (((m2HR f Φ r0 s a z z' - mean2 z) - mean1 z') + bar) ∂μ) = _
      rw [integral_add hsec_sub2 (integrable_const (μ := μ) bar)]
      rw [integral_sub hsec_sub (integrable_const (μ := μ) (mean1 z'))]
      rw [integral_sub hsec hmean2_int]
      rw [integral_const, integral_const]
      simp [μ]
      ring
    rw [hint]
    dsimp [mean1, bar, mean2] at *
    ring

/-- `L^{3/2}(q ⊗ q)` bound for the `q`-centred sharp-truncated pair kernel at
cutoff `r0 = N^{-3}`, uniformly in the reference law with `A` scaling. The
constant may depend on `M` (fixed in the lemma). -/
lemma m4HRc_Lp_bound {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    (M : ℝ) (hMpos : 0 < M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ (N : ℕ), 2 ≤ N →
          ∀ (ref : PathLossReference) (W : Phase → ℝ),
            (ref = .mixture → IsReferenceMixtureDensity W M) →
              let q := referenceOneParticleDensity f W N ref s
              let r0 : ℝ := (N : ℝ) ^ (-(3 : ℝ))
              Integrable (fun zz : Phase × Phase =>
                  |m4HRc f Φ r0 s a q zz.1 zz.2| ^ ((3 : ℝ) / 2))
                ((oneParticleMeasure q).prod (oneParticleMeasure q)) ∧
              (∫ zz : Phase × Phase,
                  |m4HRc f Φ r0 s a q zz.1 zz.2| ^ ((3 : ℝ) / 2)
                ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) ≤
                C * A ^ ((3 : ℝ) / 2) * (1 + Real.log (N : ℝ)) := by
  obtain ⟨Cρ, hCρ0, hρ⟩ := pl_spatialDensity_bound hbase
  obtain ⟨Cabs, hCabs0, hCabs⟩ := m2HR_abs_bound_Ktr hbase hframe
  obtain ⟨Cmean, hCmean0, hMean⟩ := m4_HR_means_ref hbase hframe
  obtain ⟨χ, hχ⟩ := exists_smoothCutoff
  let Mq : ℝ := Cρ + M
  have hMq0 : 0 ≤ Mq := by
    have : 0 < Mq := by dsimp [Mq]; linarith
    exact le_of_lt this
  let Bc : ℝ := Cmean * (2 + 4 * M)
  have hBc0 : 0 ≤ Bc := by
    have : 0 ≤ 2 + 4 * M := by linarith
    positivity
  let p : ℝ := (3 : ℝ) / 2
  have hp1 : 1 ≤ p := by dsimp [p]; norm_num
  have hp0 : 0 < p := by dsimp [p]; norm_num
  let rho2 : ℝ := (2 : ℝ) ^ (p - 1)
  have hrho20 : 0 ≤ rho2 := Real.rpow_nonneg (by norm_num) _
  let Cp : ℝ := 2 + 16 * Real.pi * Mq
  have hCp0 : 0 ≤ Cp := by
    have : 0 ≤ Mq := hMq0
    positivity
  let CR : ℝ := Cabs ^ p * rho2 * Cp
  have hCR0 : 0 ≤ CR := by positivity
  let CB : ℝ := Bc ^ p
  have hCB0 : 0 ≤ CB := Real.rpow_nonneg hBc0 _
  let C : ℝ := rho2 * (CR + (3 : ℝ) ^ p * CB)
  have hC0 : 0 ≤ C := by
    have h3p : 0 ≤ (3 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) _
    positivity
  refine ⟨C, hC0, fun s hs a A hA N hN ref W hWc => ?_⟩
  intro q r0
  have hA0 : 0 ≤ A := hA.1
  have hr0 : 0 < r0 := by
    dsimp [r0]
    exact Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (N : ℝ)) _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpowR : r0 = ((N : ℝ) ^ 3)⁻¹ := by
    dsimp [r0]
    rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (N : ℝ))]
    norm_num
  have hr01 : r0 ≤ 1 := by
    dsimp [r0]
    refine Real.rpow_le_one_of_one_le_of_nonpos hN1 ?_
    norm_num
  have hr0_le_inv : r0 ≤ (N : ℝ)⁻¹ := by
    rw [hpowR]
    have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
    have hN3 : (0 : ℝ) < (N : ℝ) ^ 3 := by positivity
    rw [inv_le_inv₀ hN3 hN0]
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hprod : 0 < (N : ℝ) * ((N : ℝ) ^ 2 - 1) := by
      refine mul_pos (by linarith) ?_
      nlinarith
    nlinarith [hprod]
  have hρs : ∀ y : Pos, 0 ≤ spatialDensity f s y ∧ spatialDensity f s y ≤ Cρ :=
    fun y => hρ s hs y
  obtain ⟨hqmeas, hqprob, hmarg_q⟩ :=
    m4_ref_q_data hbase hs hN hMpos.le hWc hCρ0 hρs
  haveI : IsProbabilityMeasure (oneParticleMeasure q) := hqprob
  have hmarg_q' : ∀ x : Pos,
      (∫⁻ v : Pos, ENNReal.ofReal (q (x, v))) ≤ ENNReal.ofReal Mq := by
    intro x
    exact hmarg_q x
  -- integrability and bound of H_R
  obtain ⟨hHRint, -⟩ :=
    m2HR_rpow_integrable_integral_le hbase hframe hs hA hqmeas hχ hr0 hr01 hMq0 hmarg_q'
  obtain ⟨hKtr_int, hKtr_le⟩ :=
    m2Ktr_pow32_prod_oneParticle_le hqmeas hχ hr0 hr01 hMq0 hmarg_q'
  have hlogeq : Real.log (2 / r0) = Real.log 2 + 3 * Real.log (N : ℝ) := by
    rw [hpowR]
    have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
    rw [show (2 : ℝ) / ((N : ℝ) ^ 3)⁻¹ = 2 * (N : ℝ) ^ 3 by
      field_simp [hN0.ne']]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (N : ℝ) ^ 3 ≠ 0),
      Real.log_pow]
    norm_num
  have hL_le : Real.log (2 / r0) ≤ 4 * Real.log (N : ℝ) := by
    rw [hlogeq]
    have hlogN_ge_log2 : Real.log 2 ≤ Real.log (N : ℝ) := by
      refine Real.log_le_log (by norm_num : (0 : ℝ) < 2) ?_
      exact_mod_cast hN
    linarith
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  -- pointwise H_R bound integrated
  have hHR_abs_pt : ∀ z z' : Phase,
      |m2HR f Φ r0 s a z z'| ≤ Cabs * A * (1 + ‖m2Ktr r0 (position z - position z')‖) :=
    fun z z' => hCabs s hs a A hA r0 z z'
  have hHR_pow_int : Integrable (fun zz : Phase × Phase =>
      |m2HR f Φ r0 s a zz.1 zz.2| ^ ((3 : ℝ) / 2))
      ((oneParticleMeasure q).prod (oneParticleMeasure q)) := hHRint
  -- bounds for the means
  have hMean_bounds := hMean s hs a A hA r0 hr0 hr01 N hN ref W M hMpos hWc
  let mean2 : Phase → ℝ := fun z =>
    ∫ z' : Phase, m2HR f Φ r0 s a z z' ∂(oneParticleMeasure q)
  let mean1 : Phase → ℝ := fun z' =>
    ∫ z : Phase, m2HR f Φ r0 s a z z' ∂(oneParticleMeasure q)
  let bar : ℝ := ∫ w : Phase, mean2 w ∂(oneParticleMeasure q)
  have hBmean : ∀ z : Phase, |mean2 z| ≤ Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
    intro z
    have h1 := hMean_bounds.1 z
    calc |mean2 z|
        ≤ Cmean * A * (r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ)) := h1
      _ ≤ Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
          have hMlog : 1 + M * Real.log (2 / r0) ≤ (1 + 4 * M) * (1 + Real.log (N : ℝ)) := by
            have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) := by
              refine Real.log_le_log (by norm_num : (0 : ℝ) < 2) ?_
              exact_mod_cast hN
            have hLL : Real.log (2 / r0) ≤ 4 * Real.log (N : ℝ) := hL_le
            nlinarith [hMpos.le, hlogN0, mul_nonneg hMpos.le hlogN0,
              mul_le_mul_of_nonneg_left hLL hMpos.le]
          have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
          have hA0' := hA0
          -- combine r0 ≤ 1/N and the log bound
          have hsum : r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ) ≤
              (2 + 4 * M) * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
            have h1r : r0 ≤ 1 / (N : ℝ) := by
              simpa [one_div] using hr0_le_inv
            have hdiv : (1 + M * Real.log (2 / r0)) / (N : ℝ) ≤
                ((1 + 4 * M) * (1 + Real.log (N : ℝ))) / (N : ℝ) :=
              div_le_div_of_nonneg_right hMlog hNpos.le
            have hrew : (1 : ℝ) / (N : ℝ) ≤ (1 + Real.log (N : ℝ)) / (N : ℝ) := by
              refine div_le_div_of_nonneg_right (by linarith) hNpos.le
            calc r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ)
                ≤ (1 + Real.log (N : ℝ)) / (N : ℝ) +
                    ((1 + 4 * M) * (1 + Real.log (N : ℝ))) / (N : ℝ) := by
                  exact add_le_add (le_trans h1r hrew) hdiv
              _ = (2 + 4 * M) * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
                  field_simp [hNpos.ne']; ring
          calc Cmean * A * (r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ))
              ≤ Cmean * A * ((2 + 4 * M) * (1 + Real.log (N : ℝ)) / (N : ℝ)) := by
                exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hCmean0 hA0)
            _ = Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ) := by dsimp [Bc]; ring
  have hBmean1 : ∀ z' : Phase, |mean1 z'| ≤
      Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
    intro z'
    have h1 := hMean_bounds.2 z'
    calc |mean1 z'|
        ≤ Cmean * A * (r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ)) := h1
      _ ≤ Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
          have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
          have hMlog : 1 + M * Real.log (2 / r0) ≤ (1 + 4 * M) * (1 + Real.log (N : ℝ)) := by
            have hLL : Real.log (2 / r0) ≤ 4 * Real.log (N : ℝ) := hL_le
            nlinarith [hMpos.le, hlogN0, mul_nonneg hMpos.le hlogN0,
              mul_le_mul_of_nonneg_left hLL hMpos.le]
          have hsum : r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ) ≤
              (2 + 4 * M) * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
            have h1r : r0 ≤ 1 / (N : ℝ) := by simpa [one_div] using hr0_le_inv
            have hdiv : (1 + M * Real.log (2 / r0)) / (N : ℝ) ≤
                ((1 + 4 * M) * (1 + Real.log (N : ℝ))) / (N : ℝ) :=
              div_le_div_of_nonneg_right hMlog hNpos.le
            have hrew : (1 : ℝ) / (N : ℝ) ≤ (1 + Real.log (N : ℝ)) / (N : ℝ) := by
              refine div_le_div_of_nonneg_right (by linarith) hNpos.le
            calc r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ)
                ≤ (1 + Real.log (N : ℝ)) / (N : ℝ) +
                    ((1 + 4 * M) * (1 + Real.log (N : ℝ))) / (N : ℝ) := by
                  exact add_le_add (le_trans h1r hrew) hdiv
              _ = (2 + 4 * M) * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
                  field_simp [hNpos.ne']; ring
          calc Cmean * A * (r0 + (1 + M * Real.log (2 / r0)) / (N : ℝ))
              ≤ Cmean * A * ((2 + 4 * M) * (1 + Real.log (N : ℝ)) / (N : ℝ)) := by
                exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hCmean0 hA0)
            _ = Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ) := by dsimp [Bc]; ring
  -- joint integrability of H_R to control means and measurability
  have hHRmeas := m2HR_uncurry_measurable hbase hframe hs hA r0
  have hHR_int_prod : Integrable (fun zz : Phase × Phase => m2HR f Φ r0 s a zz.1 zz.2)
      ((oneParticleMeasure q).prod (oneParticleMeasure q)) := by
    have hHRint' : Integrable (fun zz : Phase × Phase =>
        |m2HR f Φ r0 s a zz.1 zz.2| ^ ((3 : ℝ) / 2))
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) := hHRint
    have hmajor : Integrable (fun zz : Phase × Phase =>
        (1 : ℝ) + |m2HR f Φ r0 s a zz.1 zz.2| ^ ((3 : ℝ) / 2))
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) :=
      (integrable_const (μ := (oneParticleMeasure q).prod (oneParticleMeasure q)) (1 : ℝ)).add hHRint'
    refine Integrable.mono' hmajor hHRmeas.aestronglyMeasurable (Eventually.of_forall fun zz => ?_)
    rw [Real.norm_eq_abs]
    have h := real_le_one_add_rpow_three_half (norm_nonneg (m2HR f Φ r0 s a zz.1 zz.2))
    simpa [Real.norm_eq_abs] using h
  have hmean2_int : Integrable mean2 (oneParticleMeasure q) := hHR_int_prod.integral_prod_left
  have hmean1_int : Integrable mean1 (oneParticleMeasure q) := hHR_int_prod.integral_prod_right
  have hbar_bound : |bar| ≤ Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
    have h1 : |bar| ≤ ∫ w : Phase, |mean2 w| ∂(oneParticleMeasure q) := by
      dsimp [bar]
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun w : Phase => mean2 w) (μ := oneParticleMeasure q)
    have h2 : (∫ w : Phase, |mean2 w| ∂(oneParticleMeasure q)) ≤
        ∫ _w : Phase, (Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ))
          ∂(oneParticleMeasure q) := by
      refine integral_mono hmean2_int.norm (integrable_const _) fun w => ?_
      exact hBmean w
    have h3 : (∫ _w : Phase, (Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ))
          ∂(oneParticleMeasure q)) = Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ) := by
      rw [integral_const]
      simp
    exact h1.trans (h2.trans h3.le)
  -- almost-everywhere measurability of Hc
  have hmean2_asm : AEStronglyMeasurable mean2 (oneParticleMeasure q) := hmean2_int.aestronglyMeasurable
  have hmean1_asm : AEStronglyMeasurable mean1 (oneParticleMeasure q) := hmean1_int.aestronglyMeasurable
  have hHc_asm : AEStronglyMeasurable (Function.uncurry (m4HRc f Φ r0 s a q))
      ((oneParticleMeasure q).prod (oneParticleMeasure q)) := by
    have h1 : AEStronglyMeasurable (fun zz : Phase × Phase => m2HR f Φ r0 s a zz.1 zz.2)
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) := hHRmeas.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun zz : Phase × Phase => mean2 zz.1)
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) := hmean2_asm.comp_fst
    have h3 : AEStronglyMeasurable (fun zz : Phase × Phase => mean1 zz.2)
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) := hmean1_asm.comp_snd
    have h4 : AEStronglyMeasurable (fun _p : Phase × Phase => bar)
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) := aestronglyMeasurable_const
    have hfn : Function.uncurry (m4HRc f Φ r0 s a q) =
        fun zz : Phase × Phase => m2HR f Φ r0 s a zz.1 zz.2 - mean2 zz.1 - mean1 zz.2 + bar := by
      funext zz
      rfl
    rw [hfn]
    exact ((h1.sub h2).sub h3).add h4
  -- pointwise bound of Hc
  let Bconst : ℝ := Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ)
  have hBconst0 : 0 ≤ Bconst := by
    have : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
    positivity
  have hHc_pt : ∀ zz : Phase × Phase,
      |m4HRc f Φ r0 s a q zz.1 zz.2| ≤
        |m2HR f Φ r0 s a zz.1 zz.2| + 3 * Bconst := by
    intro zz
    have h2 : |mean2 zz.1| ≤ Bconst := hBmean zz.1
    have h3 : |mean1 zz.2| ≤ Bconst := hBmean1 zz.2
    have h4 : |bar| ≤ Bconst := hbar_bound
    have htri : |m4HRc f Φ r0 s a q zz.1 zz.2| ≤
        |m2HR f Φ r0 s a zz.1 zz.2| + |mean2 zz.1| + |mean1 zz.2| + |bar| := by
      change |(((m2HR f Φ r0 s a zz.1 zz.2 - mean2 zz.1) - mean1 zz.2) + bar)| ≤
        |m2HR f Φ r0 s a zz.1 zz.2| + |mean2 zz.1| + |mean1 zz.2| + |bar|
      calc |(((m2HR f Φ r0 s a zz.1 zz.2 - mean2 zz.1) - mean1 zz.2) + bar)|
          ≤ |((m2HR f Φ r0 s a zz.1 zz.2 - mean2 zz.1) - mean1 zz.2)| + |bar| :=
            abs_add_le _ _
        _ ≤ (|m2HR f Φ r0 s a zz.1 zz.2 - mean2 zz.1| + |mean1 zz.2|) + |bar| := by
            have h := abs_sub (m2HR f Φ r0 s a zz.1 zz.2 - mean2 zz.1) (mean1 zz.2)
            linarith
        _ ≤ ((|m2HR f Φ r0 s a zz.1 zz.2| + |mean2 zz.1|) + |mean1 zz.2|) + |bar| := by
            have h := abs_sub (m2HR f Φ r0 s a zz.1 zz.2) (mean2 zz.1)
            linarith
    linarith
  -- integrability and bound of Hc^p via majorants
  have hHc_pow_int : Integrable (fun zz : Phase × Phase =>
      |m4HRc f Φ r0 s a q zz.1 zz.2| ^ ((3 : ℝ) / 2))
      ((oneParticleMeasure q).prod (oneParticleMeasure q)) := by
    have hmeas_pow : AEStronglyMeasurable (fun zz : Phase × Phase =>
        |m4HRc f Φ r0 s a q zz.1 zz.2| ^ ((3 : ℝ) / 2))
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) := by
      have h1 : AEStronglyMeasurable (fun zz : Phase × Phase => |m4HRc f Φ r0 s a q zz.1 zz.2|)
          ((oneParticleMeasure q).prod (oneParticleMeasure q)) :=
        continuous_abs.comp_aestronglyMeasurable hHc_asm
      exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 2)).comp_aestronglyMeasurable h1
    have hlogN0' := hlogN0
    have h3Bpow : Integrable (fun _p : Phase × Phase => (3 * Bconst) ^ ((3 : ℝ) / 2))
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) :=
      integrable_const _
    have hmajor : Integrable (fun zz : Phase × Phase =>
        (2 : ℝ) ^ ((3 : ℝ) / 2 - 1) *
          (|m2HR f Φ r0 s a zz.1 zz.2| ^ ((3 : ℝ) / 2) +
            (3 * Bconst) ^ ((3 : ℝ) / 2)))
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) :=
      (hHR_pow_int.add h3Bpow).const_mul _
    refine Integrable.mono' hmajor hmeas_pow (Eventually.of_forall fun zz => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hbound := Real.rpow_le_rpow (abs_nonneg (m4HRc f Φ r0 s a q zz.1 zz.2))
      (hHc_pt zz) (by positivity : (0 : ℝ) ≤ (3 : ℝ) / 2)
    have habs := abs_add_rpow_le_two (p := (3 : ℝ) / 2) hp1
      |m2HR f Φ r0 s a zz.1 zz.2| (3 * Bconst)
    have hsimpl : abs (|m2HR f Φ r0 s a zz.1 zz.2| + 3 * Bconst) ^ ((3 : ℝ) / 2) =
        (|m2HR f Φ r0 s a zz.1 zz.2| + 3 * Bconst) ^ ((3 : ℝ) / 2) := by
      rw [abs_of_nonneg (by positivity)]
    rw [hsimpl] at habs
    calc |m4HRc f Φ r0 s a q zz.1 zz.2| ^ ((3 : ℝ) / 2)
        ≤ (|m2HR f Φ r0 s a zz.1 zz.2| + 3 * Bconst) ^ ((3 : ℝ) / 2) := hbound
      _ ≤ (2 : ℝ) ^ ((3 : ℝ) / 2 - 1) *
            (|m2HR f Φ r0 s a zz.1 zz.2| ^ ((3 : ℝ) / 2) +
              (3 * Bconst) ^ ((3 : ℝ) / 2)) := by
            simpa [abs_of_nonneg (abs_nonneg _), abs_mul, abs_of_nonneg hBconst0] using habs
  refine ⟨hHc_pow_int, ?_⟩
  -- explicit integral estimates
  have hHRpow_le : (∫ zz : Phase × Phase,
      |m2HR f Φ r0 s a zz.1 zz.2| ^ ((3 : ℝ) / 2)
      ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) ≤
      CR * A ^ ((3 : ℝ) / 2) * (1 + Real.log (N : ℝ)) := by
    have hpt : ∀ zz : Phase × Phase,
        |m2HR f Φ r0 s a zz.1 zz.2| ^ p ≤
          Cabs ^ p * A ^ p * rho2 *
            (1 + ‖m2Ktr r0 (position zz.1 - position zz.2)‖ ^ p) := by
      intro zz
      have hb := hHR_abs_pt zz.1 zz.2
      have h1 := Real.rpow_le_rpow (abs_nonneg _) hb hp0.le
      have h2 : (Cabs * A * (1 + ‖m2Ktr r0 (position zz.1 - position zz.2)‖)) ^ p =
          (Cabs * A) ^ p * (1 + ‖m2Ktr r0 (position zz.1 - position zz.2)‖) ^ p := by
        rw [Real.mul_rpow (mul_nonneg hCabs0 hA0) (by positivity)]
      have h3 := abs_add_rpow_le_two (p := p) hp1 (1 : ℝ)
        ‖m2Ktr r0 (position zz.1 - position zz.2)‖
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), Real.one_rpow, abs_norm] at h3
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖m2Ktr r0 (position zz.1 - position zz.2)‖)] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (mul_nonneg hCabs0 hA0) p)
      calc |m2HR f Φ r0 s a zz.1 zz.2| ^ p
          ≤ (Cabs * A * (1 + ‖m2Ktr r0 (position zz.1 - position zz.2)‖)) ^ p := h1
        _ = (Cabs * A) ^ p * (1 + ‖m2Ktr r0 (position zz.1 - position zz.2)‖) ^ p := h2
        _ ≤ Cabs ^ p * A ^ p * rho2 *
              (1 + ‖m2Ktr r0 (position zz.1 - position zz.2)‖ ^ p) := by
              rw [Real.mul_rpow hCabs0 hA0]
              dsimp [rho2]
              simpa [mul_assoc] using mul_le_mul_of_nonneg_left h3
                (mul_nonneg (Real.rpow_nonneg hCabs0 p) (Real.rpow_nonneg hA0 p))
    have hmajor_int : Integrable (fun zz : Phase × Phase =>
        Cabs ^ p * A ^ p * rho2 *
          (1 + ‖m2Ktr r0 (position zz.1 - position zz.2)‖ ^ p))
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) := by
      have h1 := (integrable_const (μ := (oneParticleMeasure q).prod (oneParticleMeasure q)) (1 : ℝ)).add hKtr_int
      exact h1.const_mul (Cabs ^ p * A ^ p * rho2)
    have hmono := integral_mono hHR_pow_int hmajor_int hpt
    have hKbound : (∫ zz : Phase × Phase,
        ‖m2Ktr r0 (position zz.1 - position zz.2)‖ ^ p
        ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) ≤
        Mq * (4 * Real.pi * Real.log (2 / r0)) + 1 := hKtr_le
    have hint_major : (∫ zz : Phase × Phase,
        Cabs ^ p * A ^ p * rho2 *
          (1 + ‖m2Ktr r0 (position zz.1 - position zz.2)‖ ^ p)
        ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) =
        Cabs ^ p * A ^ p * rho2 *
          (1 + ∫ zz : Phase × Phase,
            ‖m2Ktr r0 (position zz.1 - position zz.2)‖ ^ p
            ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) := by
      rw [integral_const_mul]
      congr 1
      have h1 := (integrable_const (μ := (oneParticleMeasure q).prod (oneParticleMeasure q)) (1 : ℝ))
      rw [integral_add h1 hKtr_int]
      dsimp [p]
      simp
    have h1log : 1 + (Mq * (4 * Real.pi * Real.log (2 / r0)) + 1) ≤ Cp * (1 + Real.log (N : ℝ)) := by
      have hL := hL_le
      have hpi := Real.pi_pos
      have hMq0 := hMq0
      have hlog0 := hlogN0
      dsimp [Cp]
      nlinarith [mul_nonneg hMq0 hlog0, mul_le_mul_of_nonneg_left hL hMq0]
    calc (∫ zz : Phase × Phase,
        |m2HR f Φ r0 s a zz.1 zz.2| ^ ((3 : ℝ) / 2)
        ∂((oneParticleMeasure q).prod (oneParticleMeasure q)))
        ≤ Cabs ^ p * A ^ p * rho2 *
          (1 + (Mq * (4 * Real.pi * Real.log (2 / r0)) + 1)) := by
          calc _ ≤ _ := hmono
            _ = Cabs ^ p * A ^ p * rho2 *
                (1 + ∫ zz : Phase × Phase,
                  ‖m2Ktr r0 (position zz.1 - position zz.2)‖ ^ p
                  ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) := hint_major
            _ ≤ Cabs ^ p * A ^ p * rho2 *
                (1 + (Mq * (4 * Real.pi * Real.log (2 / r0)) + 1)) := by
                gcongr
      _ ≤ Cabs ^ p * A ^ p * rho2 * (Cp * (1 + Real.log (N : ℝ))) := by
          exact mul_le_mul_of_nonneg_left h1log (by positivity)
      _ = CR * A ^ p * (1 + Real.log (N : ℝ)) := by dsimp [CR, p]; ring
  have hBpow_le : ((3 * Bconst) ^ p) ≤ (3 : ℝ) ^ p * CB * A ^ p * (1 + Real.log (N : ℝ)) := by
    have hBle : Bconst ≤ Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ) := le_rfl
    have hBpow : Bconst ^ p ≤ (Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ)) ^ p :=
      Real.rpow_le_rpow hBconst0 hBle hp0.le
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hden : (0 : ℝ) ≤ (N : ℝ) ^ p := Real.rpow_nonneg hNpos.le _
    have hsplit : (Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ)) ^ p =
        (Bc ^ p) * (A ^ p) * (1 + Real.log (N : ℝ)) ^ p / (N : ℝ) ^ p := by
      rw [Real.div_rpow (mul_nonneg (mul_nonneg hBc0 hA0) (by linarith)) hNpos.le]
      rw [Real.mul_rpow (mul_nonneg hBc0 hA0) (by linarith)]
      rw [Real.mul_rpow hBc0 hA0]
    have hlogbound : (1 + Real.log (N : ℝ)) ^ p / (N : ℝ) ^ p ≤
        1 + Real.log (N : ℝ) := by
      have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (N : ℝ))
        linarith
      have hlog1 : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
      have hsqrt_le : Real.sqrt (1 + Real.log (N : ℝ)) ≤ (N : ℝ) ^ p := by
        have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
        have hsq : (1 : ℝ) + Real.log (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have hsqrt : Real.sqrt (1 + Real.log (N : ℝ)) ≤ (N : ℝ) := by
          calc Real.sqrt (1 + Real.log (N : ℝ)) ≤ Real.sqrt ((N : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt hsq
            _ = (N : ℝ) := Real.sqrt_sq (Nat.cast_nonneg N)
        have hNle : (N : ℝ) ≤ (N : ℝ) ^ p := by
          dsimp [p]
          have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (N : ℝ))
            (by norm_num : (1 : ℝ) ≤ (3 : ℝ) / 2)
          simpa using this
        linarith
      have hp_eq : (1 + Real.log (N : ℝ)) ^ p =
          (1 + Real.log (N : ℝ)) * Real.sqrt (1 + Real.log (N : ℝ)) := by
        dsimp [p]
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
          Real.rpow_add_of_nonneg (by linarith) (by norm_num) (by norm_num),
          Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hp_eq]
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hNpos p)]
      calc (1 + Real.log (N : ℝ)) * Real.sqrt (1 + Real.log (N : ℝ))
          ≤ (1 + Real.log (N : ℝ)) * (N : ℝ) ^ p := by
            exact mul_le_mul_of_nonneg_left hsqrt_le (by linarith)
        _ = (1 + Real.log (N : ℝ)) * (N : ℝ) ^ p := rfl
    calc ((3 * Bconst) ^ p)
        = (3 : ℝ) ^ p * Bconst ^ p := by
          rw [Real.mul_rpow (by norm_num) hBconst0]
      _ ≤ (3 : ℝ) ^ p * (Bc * A * (1 + Real.log (N : ℝ)) / (N : ℝ)) ^ p := by
          gcongr
      _ = (3 : ℝ) ^ p * CB * A ^ p *
            ((1 + Real.log (N : ℝ)) ^ p / (N : ℝ) ^ p) := by
          rw [hsplit]; dsimp [CB]; ring
      _ ≤ (3 : ℝ) ^ p * CB * A ^ p * (1 + Real.log (N : ℝ)) := by
          gcongr
      _ = (3 : ℝ) ^ p * CB * A ^ p * (1 + Real.log (N : ℝ)) := rfl
  have hHc_le_major : (∫ zz : Phase × Phase,
      |m4HRc f Φ r0 s a q zz.1 zz.2| ^ ((3 : ℝ) / 2)
      ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) ≤
      rho2 * ((∫ zz : Phase × Phase,
        |m2HR f Φ r0 s a zz.1 zz.2| ^ ((3 : ℝ) / 2)
        ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) +
        (3 * Bconst) ^ p) := by
    have hpt : ∀ zz : Phase × Phase,
        |m4HRc f Φ r0 s a q zz.1 zz.2| ^ ((3 : ℝ) / 2) ≤
          rho2 * (|m2HR f Φ r0 s a zz.1 zz.2| ^ p + (3 * Bconst) ^ p) := by
      intro zz
      have hbound := Real.rpow_le_rpow (abs_nonneg (m4HRc f Φ r0 s a q zz.1 zz.2))
        (hHc_pt zz) hp0.le
      have habs := abs_add_rpow_le_two (p := p) hp1 |m2HR f Φ r0 s a zz.1 zz.2| (3 * Bconst)
      have hsimpl : abs (|m2HR f Φ r0 s a zz.1 zz.2| + 3 * Bconst) ^ p =
          (|m2HR f Φ r0 s a zz.1 zz.2| + 3 * Bconst) ^ p := by
        rw [abs_of_nonneg (by positivity)]
      rw [hsimpl] at habs
      calc |m4HRc f Φ r0 s a q zz.1 zz.2| ^ p
          ≤ (|m2HR f Φ r0 s a zz.1 zz.2| + 3 * Bconst) ^ p := hbound
        _ ≤ rho2 * (|m2HR f Φ r0 s a zz.1 zz.2| ^ p + (3 * Bconst) ^ p) := by
            simpa [rho2, abs_of_nonneg (abs_nonneg _), abs_of_nonneg hBconst0] using habs
    have hmajor_int : Integrable (fun zz : Phase × Phase =>
        rho2 * (|m2HR f Φ r0 s a zz.1 zz.2| ^ p + (3 * Bconst) ^ p))
        ((oneParticleMeasure q).prod (oneParticleMeasure q)) :=
      (hHR_pow_int.add (integrable_const _)).const_mul _
    have hmono := integral_mono hHc_pow_int hmajor_int hpt
    have hmajval : (∫ zz : Phase × Phase,
        rho2 * (|m2HR f Φ r0 s a zz.1 zz.2| ^ p + (3 * Bconst) ^ p)
        ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) =
        rho2 * ((∫ zz : Phase × Phase,
          |m2HR f Φ r0 s a zz.1 zz.2| ^ p
          ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) +
          ∫ _p : Phase × Phase, (3 * Bconst) ^ p
            ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) := by
      rw [integral_const_mul, integral_add hHR_pow_int (integrable_const _)]
    rw [hmajval] at hmono
    have hconstval : (∫ _p : Phase × Phase, (3 * Bconst) ^ p
        ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) = (3 * Bconst) ^ p := by
      rw [integral_const]
      haveI : IsProbabilityMeasure ((oneParticleMeasure q).prod (oneParticleMeasure q)) := inferInstance
      simp
    rw [hconstval] at hmono
    exact hmono
  calc (∫ zz : Phase × Phase, |m4HRc f Φ r0 s a q zz.1 zz.2| ^ ((3 : ℝ) / 2)
        ∂((oneParticleMeasure q).prod (oneParticleMeasure q)))
      ≤ rho2 * ((∫ zz : Phase × Phase, |m2HR f Φ r0 s a zz.1 zz.2| ^ p
          ∂((oneParticleMeasure q).prod (oneParticleMeasure q))) + (3 * Bconst) ^ p) := hHc_le_major
    _ ≤ rho2 * (CR * A ^ p * (1 + Real.log (N : ℝ)) +
          (3 : ℝ) ^ p * CB * A ^ p * (1 + Real.log (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hrho20
          exact add_le_add hHRpow_le hBpow_le
    _ = C * A ^ p * (1 + Real.log (N : ℝ)) := by
          dsimp [C, p]
          ring

end

end RieszChaos.ProofsB
