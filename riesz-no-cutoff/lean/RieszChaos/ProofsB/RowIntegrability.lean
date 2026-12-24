module

public import RieszChaos.ProofsB.InterfaceAudit
public import RieszChaos.ProofsB.KernelBridge
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Row integrability of the linearised and transposed pulled-back kernels

Under `PathLossProfile`, at fixed `t ∈ profileTimeInterval T` and fixed
outer phase point `z`, the physical linearised kernel
`y ↦ linearisedKernel 2 f t y z` is integrable against `vlasovMeasure f t`;
pushing forward by `Φ t 0` gives integrability of the transposed
pulled-back kernel `z' ↦ transposedKernel (pulledBackKernel 2 f Φ t) z z'`
against `vlasovMeasure f 0`.
-/

@[expose] public section

open MeasureTheory Topology Set
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- Formula for the velocity score as a continuous linear map in the
velocity derivative. -/
theorem pl_velocityScore_formula {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    velocityScore f t z =
      (f t z)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
  have hne : f t z ≠ 0 := (h.positive t ht z).ne'
  apply ext_inner_right ℝ
  intro w
  rw [inner_smul_left]
  have hL : ⟪(InnerProductSpace.toDual ℝ Pos).symm
      ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)), w⟫_ℝ =
      (fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos) w := by
    rw [InnerProductSpace.toDual_symm_apply]
  rw [hL]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [← pl_score_inner h ht z w]
  have hone : (starRingEnd ℝ) (f t z)⁻¹ * (f t z * ⟪velocityScore f t z, w⟫_ℝ) =
      ⟪velocityScore f t z, w⟫_ℝ := by
    rw [show (starRingEnd ℝ) (f t z)⁻¹ = (f t z)⁻¹ by simp]
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hone]

/-- Continuity of the velocity score at the `PathLossProfile` level. -/
theorem pl_velocityScore_continuous {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (velocityScore f t) := by
  have hformula : velocityScore f t = fun z : Phase =>
      (f t z)⁻¹ • (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    funext z
    exact pl_velocityScore_formula h ht z
  rw [hformula]
  have hfcont : Continuous (f t) := (h.contDiff_two t ht).continuous
  have hne : ∀ z : Phase, f t z ≠ 0 := fun z => (h.positive t ht z).ne'
  have hfd : Continuous fun z : Phase => fderiv ℝ (f t) z :=
    (h.contDiff_two t ht).continuous_fderiv (by norm_num)
  have hL : Continuous fun z : Phase =>
      (fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos) :=
    hfd.clm_comp continuous_const
  have h2 : Continuous fun z : Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) :=
    (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp hL
  exact (hfcont.inv₀ hne).smul h2

/-- Uniform bound on the velocity score from `score_boundedLipschitz`. -/
theorem pl_velocityScore_bounded {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖velocityScore f t z‖ ≤ C :=
  h.score_boundedLipschitz.bounded

/-- Measurability of the physical linearised kernel in its first variable
with the second variable fixed. -/
theorem pl_linearisedKernel_measurable {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    Measurable fun y : Phase => linearisedKernel 2 f t y z := by
  have hψ : Measurable fun y : Phase => velocityScore f t y :=
    (pl_velocityScore_continuous h ht).measurable
  have hK : Measurable fun y : Phase =>
      rieszKernel 2 (position y - position z) :=
    (pr_rieszKernel_measurable 2).comp
      ((continuous_fst.sub continuous_const : Continuous fun y : Phase => position y - position z)).measurable
  have hE : Measurable fun y : Phase => rieszField 2 f t (position y) :=
    (pl_field_continuous h ht).measurable
  have hforce : Measurable fun y : Phase => linearisedForceKernel 2 f t y z := by
    unfold linearisedForceKernel
    exact hK.sub hE
  unfold linearisedKernel
  exact Measurable.inner hψ hforce

/-- Integrability of the physical linearised kernel in its first variable
against `vlasovMeasure f t`, at fixed outer point `z`. -/
theorem pl_linearisedKernel_integrable {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : PathLossProfile T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    Integrable (fun y : Phase => linearisedKernel 2 f t y z) (vlasovMeasure f t) := by
  rw [pl_vlasov_integrable h ht]
  obtain ⟨Cψ, hCψ0, hCψ⟩ := pl_velocityScore_bounded h
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded h
  have hKint : Integrable (fun y : Phase =>
      ‖f t y • rieszKernel 2 (position z - position y)‖) (volume : Measure Phase) :=
    (pl_riesz_integrable h ht (position z)).norm
  have hEint : Integrable (fun y : Phase => CE * ‖f t y‖) (volume : Measure Phase) :=
    (h.classical.integrable t ht).norm.const_mul CE
  have hM : Integrable (fun y : Phase =>
      Cψ * (‖f t y • rieszKernel 2 (position z - position y)‖ + CE * ‖f t y‖))
      (volume : Measure Phase) :=
    (hKint.add hEint).const_mul Cψ
  refine hM.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · exact ((h.measurable_of_mem ht).smul
      (pl_linearisedKernel_measurable h ht z)).aestronglyMeasurable
  · have hfy : 0 ≤ f t y := (h.positive t ht y).le
    have hKeq : ‖rieszKernel 2 (position y - position z)‖ =
        ‖rieszKernel 2 (position z - position y)‖ := by
      rw [show position y - position z = -(position z - position y) by abel,
        rieszKernel_neg, norm_neg]
    have hinner : |⟪velocityScore f t y, linearisedForceKernel 2 f t y z⟫_ℝ| ≤
        ‖velocityScore f t y‖ * ‖linearisedForceKernel 2 f t y z‖ :=
      abs_real_inner_le_norm _ _
    have hforce : ‖linearisedForceKernel 2 f t y z‖ ≤
        ‖rieszKernel 2 (position z - position y)‖ + CE := by
      unfold linearisedForceKernel
      calc ‖rieszKernel 2 (position y - position z) - rieszField 2 f t (position y)‖
          ≤ ‖rieszKernel 2 (position y - position z)‖ + ‖rieszField 2 f t (position y)‖ :=
            norm_sub_le _ _
        _ ≤ ‖rieszKernel 2 (position z - position y)‖ + CE := by
            rw [hKeq]
            gcongr
            exact hCE t ht (position y)
    have hlin : ‖linearisedKernel 2 f t y z‖ ≤
        Cψ * (‖rieszKernel 2 (position z - position y)‖ + CE) := by
      unfold linearisedKernel
      calc ‖⟪velocityScore f t y, linearisedForceKernel 2 f t y z⟫_ℝ‖
          = |⟪velocityScore f t y, linearisedForceKernel 2 f t y z⟫_ℝ| := rfl
        _ ≤ ‖velocityScore f t y‖ * ‖linearisedForceKernel 2 f t y z‖ := hinner
        _ ≤ Cψ * (‖rieszKernel 2 (position z - position y)‖ + CE) := by
            exact mul_le_mul (hCψ t ht y) hforce (norm_nonneg _) hCψ0
    rw [norm_smul, Real.norm_of_nonneg hfy]
    have hfK : ‖f t y • rieszKernel 2 (position z - position y)‖ =
        f t y * ‖rieszKernel 2 (position z - position y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hfy]
    rw [hfK]
    calc f t y * ‖linearisedKernel 2 f t y z‖
        ≤ f t y * (Cψ * (‖rieszKernel 2 (position z - position y)‖ + CE)) :=
          mul_le_mul_of_nonneg_left hlin hfy
      _ = Cψ * (f t y * ‖rieszKernel 2 (position z - position y)‖ + CE * f t y) := by ring

/-- The forward characteristic `Φ t 0` is a measurable embedding. -/
theorem pl_forwardCharacteristic_measurableEmbedding {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    MeasurableEmbedding (Φ t 0) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    Set.mem_Icc.2 ⟨le_rfl, (Set.mem_Icc.1 ht).1.trans (Set.mem_Icc.1 ht).2⟩
  have hid := hframe.characteristics.identity
  have hcomp := hframe.characteristics.composition
  have hleft : ∀ z, Φ 0 t (Φ t 0 z) = z := fun z => by
    rw [hcomp 0 h0 t ht 0 h0 z, hid 0 h0 z]
  have hright : ∀ w, Φ t 0 (Φ 0 t w) = w := fun w => by
    rw [hcomp t ht 0 h0 t ht w, hid t ht w]
  have hrange : Set.range (Φ t 0) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨Φ 0 t w, hright w⟩
  exact MeasurableEmbedding.of_measurable_inverse (hframe.pushes_measure t ht).measurable
    (by rw [hrange]; exact MeasurableSet.univ)
    (hframe.pushes_measure_backward t ht).measurable hleft

/-- Integrability of the transposed pulled-back kernel
`z' ↦ transposedKernel (pulledBackKernel 2 f Φ t) z z'` against the fixed
initial measure `vlasovMeasure f 0`. -/
theorem pl_transposedPulledBackKernel_integrable {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) :
    Integrable (fun z' : Phase =>
        transposedKernel (pulledBackKernel 2 f Φ t) z z') (vlasovMeasure f 0) := by
  have emb := pl_forwardCharacteristic_measurableEmbedding hframe ht
  have hg : Integrable (fun y : Phase => linearisedKernel 2 f t y (Φ t 0 z))
      (vlasovMeasure f t) :=
    pl_linearisedKernel_integrable h ht (Φ t 0 z)
  have hcomp : Integrable ((fun y : Phase => linearisedKernel 2 f t y (Φ t 0 z)) ∘ (Φ t 0))
      (vlasovMeasure f 0) :=
    ((hframe.pushes_measure t ht).integrable_comp_emb emb).2 hg
  refine hcomp.congr (Filter.Eventually.of_forall fun z' => ?_)
  simp [transposedKernel, pulledBackKernel]

end RieszChaos.ProofsB
