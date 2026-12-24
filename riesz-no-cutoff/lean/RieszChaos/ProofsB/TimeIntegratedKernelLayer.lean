module

public import RieszChaos.ProofsB.EqUAssembly
public import RieszChaos.ProofsB.JointMeasurable
public import RieszChaos.ProofsB.PulledBackJointIntegrable

/-!
# Measurability and Hilbert–Schmidt membership layer for `ShellKernelBound`

This file supplies the measure-theoretic boilerplate of
`ProofsB.ShellKernelBound D t`: for the pulled-back kernel, the pointwise time
integral over `[0,s]` is a.e. strongly measurable on `μ₀ × μ₀`, its sections
are a.e. time-integrable, and a finite squared `L²` bound together with
integrability of the square turns it into an `IsHilbertSchmidtKernel` with the
corresponding `kernelHSNorm` bound.  It also records the degenerate `s = 0`
and monotonicity lemmas.

The remaining analytic input is the scalar squared-norm estimate
`kernelHSNormSq μ₀ (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s) ≤ (C √s)²`
together with integrability of its square; `shellKernelBound_of_kernelHSNormSq`
then produces `ProofsB.ShellKernelBound D t`.
-/

@[expose] public section

set_option linter.style.haveILetI false

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-! ## General measurability of pointwise time-integrated kernels -/

/-- If `(s,z,z') ↦ K s z z'` is a.e. strongly measurable for
`(volume.restrict (uIoc a b)) × (μ × μ)`, then its pointwise time integral
`(z,z') ↦ ∫ s in a..b, K s z z'` is a.e. strongly measurable for `μ × μ`. -/
theorem aeStronglyMeasurable_timeIntegratedKernel
    (K : ℝ → Phase → Phase → ℝ) {μ : Measure Phase} [SFinite μ]
    {a b : ℝ} (hab : a ≤ b)
    (hK : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ))) :
    AEStronglyMeasurable
      (Function.uncurry (timeIntegratedKernel K a b))
      (μ.prod μ) := by
  have hswap : AEStronglyMeasurable
      (fun q : (Phase × Phase) × ℝ => K q.2 q.1.1 q.1.2)
      ((μ.prod μ).prod (volume.restrict (Set.uIoc a b))) :=
    hK.prod_swap
  have hint := hswap.integral_prod_right'
  refine hint.congr ?_
  filter_upwards with p
  simp only [Function.uncurry, timeIntegratedKernel]
  rw [intervalIntegral.integral_of_le hab, Set.uIoc_of_le hab]

/-! ## The pulled-back kernel on `[0,s]` -/

/-- For the pulled-back kernel, the time-integrated kernel on `[0,s]` is
a.e. strongly measurable on `μ₀ × μ₀`. -/
theorem aeStronglyMeasurable_timeIntegratedKernel_pulledBack_data
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (D : LinearisedData α T f) {t s : ℝ}
    (ht : t ∈ profileTimeInterval T) (hs : s ∈ Set.Icc (0 : ℝ) t) :
    AEStronglyMeasurable
      (Function.uncurry
        (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hsProf : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, ht.2]⟩
  exact aeStronglyMeasurable_timeIntegratedKernel (pulledBackKernel α f D.Φ)
    hs.1 (aeStronglyMeasurable_pulledBackKernel_joint hbase hα D.frame h0 hsProf)

/-- Joint integrability of the pulled-back kernel itself on
`[0,s] × (Phase × Phase)` against time times `μ₀ × μ₀`, with no test
functions inserted.  This is `pulledBackKernel_jointIntegrable` specialized
to the constant unit test functions. -/
theorem integrable_pulledBackKernel_joint
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (D : LinearisedData α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Integrable (fun q : ℝ × (Phase × Phase) =>
      pulledBackKernel α f D.Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let c : Lp ℝ 2 (vlasovMeasure f 0) := constOneLp (vlasovMeasure f 0)
  have hj := pulledBackKernel_jointIntegrable hbase hα D.frame hs.1 h0 hs c c
  have hc : (c : Phase → ℝ) =ᵐ[vlasovMeasure f 0] fun _ => (1 : ℝ) := by
    filter_upwards [Lp.coeFn_const (p := 2) (μ := vlasovMeasure f 0) (c := (1 : ℝ))]
      with z hz
    simpa [c, constOneLp, Function.const] using hz
  have hρ : QuasiMeasurePreserving (Prod.snd : Phase × Phase → Phase)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) (vlasovMeasure f 0) :=
    Measure.quasiMeasurePreserving_snd
  have hcρ : (fun p : Phase × Phase => (c : Phase → ℝ) p.2) =ᵐ[
      (vlasovMeasure f 0).prod (vlasovMeasure f 0)] fun _ => (1 : ℝ) := by
    filter_upwards [hρ.ae_eq_comp hc] with p hp
    simpa [Function.comp] using hp
  have hνρ : QuasiMeasurePreserving
      (Prod.snd : ℝ × (Phase × Phase) → Phase × Phase)
      ((volume.restrict (Set.uIoc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    Measure.quasiMeasurePreserving_snd
  have hc2 : (fun q : ℝ × (Phase × Phase) => (c : Phase → ℝ) q.2.2) =ᵐ[
      (volume.restrict (Set.uIoc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))] fun _ => (1 : ℝ) := by
    filter_upwards [hνρ.ae_eq_comp hcρ] with q hq
    simpa [Function.comp] using hq
  have hfst : QuasiMeasurePreserving (Prod.fst : Phase × Phase → Phase)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) (vlasovMeasure f 0) :=
    Measure.quasiMeasurePreserving_fst
  have hqmp : QuasiMeasurePreserving
      (fun q : ℝ × (Phase × Phase) => q.2.1)
      ((volume.restrict (Set.uIoc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) (vlasovMeasure f 0) :=
    hfst.comp hνρ
  have hc1 : (fun q : ℝ × (Phase × Phase) => (c : Phase → ℝ) q.2.1) =ᵐ[
      (volume.restrict (Set.uIoc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))] fun _ => (1 : ℝ) := by
    filter_upwards [hqmp.ae_eq_comp hc] with q hq
    simpa [Function.comp] using hq
  refine hj.congr ?_
  filter_upwards [hc2, hc1] with q h2 h1
  simp [h2, h1]

/-- A.e. time-integrability of the sections of the pulled-back kernel on
`[0,s]` against `μ₀ × μ₀`. -/
theorem ae_integrable_pulledBackKernel_sections
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (D : LinearisedData α T f) {t s : ℝ}
    (ht : t ∈ profileTimeInterval T) (hs : s ∈ Set.Icc (0 : ℝ) t) :
    ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
      Integrable (fun r : ℝ => pulledBackKernel α f D.Φ r p.1 p.2)
        (volume.restrict (Set.uIoc 0 s)) := by
  have hsProf : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, ht.2]⟩
  exact (integrable_pulledBackKernel_joint hbase hα D hsProf).prod_left_ae

/-- If `(t,t',x) ↦ g t x * g t' x` is integrable over a product of two
restricted time intervals and a measure `μ`, then the squared interval
integral `x ↦ (∫ t in 0..s, g t x)²` is integrable against `μ`.  This is the
Fubini step that supplies `Integrable` of the squared time-integrated kernel
once the joint product kernel is known to be integrable. -/
theorem integrable_sq_intervalIntegral_of_joint
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {g : ℝ → X → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hint : Integrable
      (fun q : (ℝ × ℝ) × X => g q.1.1 q.2 * g q.1.2 q.2)
      (((volume.restrict (Set.uIoc 0 s)).prod
        (volume.restrict (Set.uIoc 0 s))).prod μ)) :
    Integrable (fun x : X => (∫ t in (0 : ℝ)..s, g t x) ^ 2) μ := by
  have h := hint.integral_prod_right
  refine h.congr ?_
  filter_upwards with x
  rw [integral_prod_mul (μ := volume.restrict (Set.uIoc 0 s))
    (ν := volume.restrict (Set.uIoc 0 s)) (f := fun t => g t x) (g := fun t => g t x)]
  rw [intervalIntegral.integral_of_le hs, Set.uIoc_of_le hs]
  ring

/-! ## Squared-norm bound to Hilbert–Schmidt kernel membership -/

/-- An a.e. strongly measurable real kernel whose square is integrable is a
Hilbert–Schmidt kernel. -/
theorem isHilbertSchmidtKernel_of_integrable_sq
    {μ : Measure Phase} [SFinite μ] {K : Phase → Phase → ℝ}
    (hmeas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    (hint : Integrable (fun p : Phase × Phase => (K p.1 p.2) ^ 2) (μ.prod μ)) :
    IsHilbertSchmidtKernel μ K :=
  (memLp_two_iff_integrable_sq hmeas).2 (by simpa [Function.uncurry] using hint)

/-- A finite scalar squared-norm bound gives Hilbert–Schmidt membership and
the corresponding `kernelHSNorm` bound. -/
theorem kernelHSNorm_le_of_kernelHSNormSq
    {μ : Measure Phase} [SFinite μ] {K : Phase → Phase → ℝ}
    (hmeas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    (hint : Integrable (fun p : Phase × Phase => (K p.1 p.2) ^ 2) (μ.prod μ))
    {R : ℝ} (hR : 0 ≤ R) (hle : kernelHSNormSq μ K ≤ R ^ 2) :
    IsHilbertSchmidtKernel μ K ∧ kernelHSNorm μ K ≤ R := by
  refine ⟨isHilbertSchmidtKernel_of_integrable_sq hmeas hint, ?_⟩
  unfold kernelHSNorm
  calc Real.sqrt (kernelHSNormSq μ K) ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hle
    _ = R := Real.sqrt_sq hR

/-- **Constructor for `ShellKernelBound` from the scalar squared-norm bound.**
The measurability/membership part is supplied here by
`aeStronglyMeasurable_timeIntegratedKernel_pulledBack_data`; the only remaining
input is integrability of the squared time-integrated kernel and the scalar
bound `kernelHSNormSq ≤ (C √s)²`. -/
theorem shellKernelBound_of_kernelHSNormSq
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) t,
      Integrable (fun p : Phase × Phase =>
        (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s p.1 p.2) ^ 2)
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ∧
      kernelHSNormSq (vlasovMeasure f 0)
        (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s) ≤
          (C * Real.sqrt s) ^ 2) :
    ShellKernelBound D t := by
  obtain ⟨C, hC0, hC⟩ := hbound
  refine ⟨C, hC0, fun s hs => ?_⟩
  obtain ⟨hint, hle⟩ := hC s hs
  have hmeas := aeStronglyMeasurable_timeIntegratedKernel_pulledBack_data hbase hα D ht hs
  exact kernelHSNorm_le_of_kernelHSNormSq hmeas hint
    (mul_nonneg hC0 (Real.sqrt_nonneg s)) hle

/-! ## Degenerate time and monotonicity -/

/-- The pointwise time integral over an empty interval `[a,a]` is the zero
kernel. -/
theorem timeIntegratedKernel_self (K : ℝ → Phase → Phase → ℝ) (a : ℝ) :
    timeIntegratedKernel K a a = fun _ _ => 0 := by
  funext x y
  simp [timeIntegratedKernel]

/-- The time-integrated kernel on `[a,a]` is a Hilbert–Schmidt kernel. -/
theorem isHilbertSchmidtKernel_timeIntegratedKernel_self
    (μ : Measure Phase) (K : ℝ → Phase → Phase → ℝ) (a : ℝ) :
    IsHilbertSchmidtKernel μ (timeIntegratedKernel K a a) := by
  rw [timeIntegratedKernel_self]
  exact isHilbertSchmidtKernel_zero μ

/-- The Hilbert–Schmidt kernel norm on the degenerate interval `[a,a]` is
zero. -/
theorem kernelHSNorm_timeIntegratedKernel_self
    (μ : Measure Phase) (K : ℝ → Phase → Phase → ℝ) (a : ℝ) :
    kernelHSNorm μ (timeIntegratedKernel K a a) = 0 := by
  rw [timeIntegratedKernel_self]
  exact kernelHSNorm_zero μ

/-- Restriction of `ShellKernelBound` to a smaller time horizon. -/
theorem ShellKernelBound.of_le {D : LinearisedData α T f} {t t' : ℝ}
    (h : ShellKernelBound D t) (htt : t' ≤ t) : ShellKernelBound D t' := by
  obtain ⟨C, hC0, hC⟩ := h
  exact ⟨C, hC0, fun s hs => hC s ⟨hs.1, hs.2.trans htt⟩⟩

/-- **Reduction of both frozen covariance nodes to the scalar squared-norm
bound.**  Given the scalar `kernelHSNormSq ≤ (C √s)²` bound and square
integrability, the constructor `shellKernelBound_of_kernelHSNormSq` produces
`ShellKernelBound D t`, and the existing `EqUAssembly` closing terms then give
the frozen `A_t` and `sigma_sub_one` conclusions. -/
theorem covariance_closing_of_kernelHSNormSq
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) t,
      Integrable (fun p : Phase × Phase =>
        (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s p.1 p.2) ^ 2)
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ∧
      kernelHSNormSq (vlasovMeasure f 0)
        (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s) ≤
          (C * Real.sqrt s) ^ 2) :
    (IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
        IsStrictlyPositive (1 + A_t D.Ufam t)) ∧
      IsHilbertSchmidt (centredSigmaOperator D t ht - 1) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hK : ShellKernelBound D t :=
    shellKernelBound_of_kernelHSNormSq hbase hα D ht hbound
  exact ⟨A_t_hilbertSchmidt_selfAdjoint_positive_of_kernel_autoJoint
      hα1 hαmax hbase hstrong D ht hK,
    sigma_sub_one_hilbertSchmidt_of_kernel_autoJoint
      hα1 hαmax hbase hstrong D t ht hK⟩

/-- The degenerate `t = 0` instance of `ShellKernelBound` holds
unconditionally: the only `s ∈ [0,0]` is `s = 0`, where the time-integrated
kernel vanishes. -/
theorem shellKernelBound_zero (D : LinearisedData α T f) :
    ShellKernelBound D 0 := by
  refine ⟨0, le_rfl, fun s hs => ?_⟩
  have hs0 : s = 0 := le_antisymm hs.2 hs.1
  subst hs0
  rw [timeIntegratedKernel_self]
  refine ⟨isHilbertSchmidtKernel_zero _, ?_⟩
  rw [kernelHSNorm_zero]
  simp

end RieszChaos.ProofsB
