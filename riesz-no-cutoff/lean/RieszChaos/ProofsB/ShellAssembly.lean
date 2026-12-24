module

public import RieszChaos.ProofsB.KernelHSBridge
public import RieszChaos.ProofsB.EqUAssembly
public import RieszChaos.ProofsB.JointMeasurable

/-!
# Assembly of `ShellKernelBound` from a pointwise dyadic shell decomposition

This module is the kernel-to-operator bridge between the analytic shell
estimates of TeX 383--455 and the recorded interface `ShellKernelBound` of
`ProofsB/EqUAssembly.lean`.

It records the exact form of the shell decomposition consumed by the bridge:
for every `s ∈ [0,t]`, the time-integrated pulled-back kernel is an a.e. limit
of a bounded smooth/base term plus dyadic-shell finite sums, with base bound
`C s` and shell `j` bound `C √s · 2^{-j(2-α)}`.  Geometric summation yields
`kernelHSNorm ≤ C' √s` and hence `ShellKernelBound D t`, and the closing
terms for the two covariance nodes follow from `ProofsB/EqUAssembly.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

set_option linter.style.haveILetI false

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Measurability of the time-integrated pulled-back kernel in the two
initial-phase variables, from joint measurability of the pulled-back kernel
in time and phase and `AEStronglyMeasurable.integral_prod_right'`. -/
theorem aeStronglyMeasurable_timeIntegratedKernel_pulledBack
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) {s : ℝ}
    (h0 : (0 : ℝ) ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    (h0s : 0 ≤ s) :
    AEStronglyMeasurable
      (Function.uncurry (timeIntegratedKernel (pulledBackKernel α f Φ) 0 s))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  let ρ : Measure (Phase × Phase) := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let m : Measure ℝ := volume.restrict (Set.uIoc 0 s)
  have hjoint : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        pulledBackKernel α f Φ q.1 q.2.1 q.2.2) (m.prod ρ) :=
    aeStronglyMeasurable_pulledBackKernel_joint hbase hα hframe h0 hs
  have hswap : AEStronglyMeasurable
      (fun q : (Phase × Phase) × ℝ =>
        pulledBackKernel α f Φ q.2 q.1.1 q.1.2) (ρ.prod m) := by
    simpa [Function.comp_def] using hjoint.prod_swap
  have hint : AEStronglyMeasurable
      (fun p : Phase × Phase =>
        ∫ t, pulledBackKernel α f Φ t p.1 p.2 ∂m) ρ := by
    simpa [Function.comp_def] using hswap.integral_prod_right'
  have hEq : Function.uncurry (timeIntegratedKernel (pulledBackKernel α f Φ) 0 s) =
      fun p : Phase × Phase =>
        ∫ t, pulledBackKernel α f Φ t p.1 p.2 ∂m := by
    funext p
    simp only [Function.uncurry, timeIntegratedKernel]
    rw [intervalIntegral.integral_of_le h0s]
    change (∫ t in Set.Ioc 0 s, pulledBackKernel α f Φ t p.1 p.2 ∂volume) =
      ∫ t, pulledBackKernel α f Φ t p.1 p.2 ∂(volume.restrict (Set.uIoc 0 s))
    rw [Set.uIoc_of_le h0s]
  rw [hEq]
  exact hint

/-- Exact shell-decomposition data needed at a fixed time `s`: a
Hilbert--Schmidt base term of norm at most `C s`, and Hilbert--Schmidt dyadic
shells `Kj j` with norm at most `C √s · 2^{-j(2-α)}`, whose finite partial
sums together with the base term converge a.e. to the time-integrated
pulled-back kernel. -/
def ShellKernelDecomp (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s C : ℝ) : Prop :=
  ∃ (K0 : Phase → Phase → ℝ) (Kj : ℕ → Phase → Phase → ℝ),
    IsHilbertSchmidtKernel (vlasovMeasure f 0) K0 ∧
    kernelHSNorm (vlasovMeasure f 0) K0 ≤ C * s ∧
    (∀ j, IsHilbertSchmidtKernel (vlasovMeasure f 0) (Kj j)) ∧
    (∀ j, kernelHSNorm (vlasovMeasure f 0) (Kj j) ≤
      C * Real.sqrt s * (2 : ℝ) ^ (-(j : ℝ) * (2 - α))) ∧
    ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
      Tendsto (fun N => K0 p.1 p.2 + ∑ j ∈ Finset.range N, Kj j p.1 p.2) atTop
        (𝓝 (timeIntegratedKernel (pulledBackKernel α f Φ) 0 s p.1 p.2))

/-- Dyadic shell decomposition at every `s ∈ [0,t]` implies
`ShellKernelBound D t`, for `1 < α < 2`. -/
theorem shellKernelBound_of_shell_decomp
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α < 2)
    (D : LinearisedData α T f) {t C : ℝ} (hC0 : 0 ≤ C)
    (ht : t ∈ profileTimeInterval T)
    (hdecomp : ∀ s ∈ Set.Icc (0 : ℝ) t, ShellKernelDecomp α f D.Φ s C) :
    ShellKernelBound D t := by
  haveI := D.finiteMeasure
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hd : 0 < 2 - α := by linarith
  set r : ℝ := (2 : ℝ) ^ (-(2 - α)) with hrdef
  have hr0 : 0 ≤ r := le_of_lt (Real.rpow_pos_of_pos (by norm_num) (-(2 - α)))
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hone : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
  have ht0 : 0 ≤ t := ht.1
  have hC'0 : 0 ≤ C * (1 + t) + C * (1 - r)⁻¹ :=
    add_nonneg (mul_nonneg hC0 (by linarith)) (mul_nonneg hC0 hone)
  refine ⟨C * (1 + t) + C * (1 - r)⁻¹, hC'0, fun s hs => ?_⟩
  have h0s : 0 ≤ s := hs.1
  have hst : s ≤ t := hs.2
  have hsProf : s ∈ profileTimeInterval T := ⟨h0s, hst.trans ht.2⟩
  obtain ⟨K0, Kj, hK0, hK0n, hKj, hKjn, hlim⟩ := hdecomp s hs
  have hmeas : AEMeasurable
      (Function.uncurry (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    (aeStronglyMeasurable_timeIntegratedKernel_pulledBack hbase hα D.frame
      h0 hsProf h0s).aemeasurable
  have hB0 : 0 ≤ C * s := mul_nonneg hC0 h0s
  have hB : 0 ≤ C * Real.sqrt s := mul_nonneg hC0 (Real.sqrt_nonneg s)
  have hdcomp := isHilbertSchmidtKernel_of_dyadic_decomp (μ := vlasovMeasure f 0)
    (K := timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s)
    (K0 := K0) (Kj := Kj) (B0 := C * s) (B := C * Real.sqrt s) (d := 2 - α)
    hB0 hB hd hmeas hK0 hK0n hKj hKjn hlim
  refine ⟨hdcomp.1, ?_⟩
  have hs_sqrt : s ≤ (1 + t) * Real.sqrt s := by
    have hsqrt_le : Real.sqrt s ≤ 1 + t := by
      have h1 : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt hst
      have h2 : Real.sqrt t ≤ 1 + t := by
        have ht0 : 0 ≤ t := ht.1
        nlinarith [Real.sq_sqrt ht0, Real.sqrt_nonneg t,
          sq_nonneg (Real.sqrt t - 1)]
      linarith
    calc s = Real.sqrt s * Real.sqrt s := (Real.mul_self_sqrt h0s).symm
      _ ≤ (1 + t) * Real.sqrt s :=
        mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg s)
  calc kernelHSNorm (vlasovMeasure f 0)
          (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s)
      ≤ C * s + C * Real.sqrt s * (1 - r)⁻¹ := hdcomp.2
    _ = C * s + C * (1 - r)⁻¹ * Real.sqrt s := by ring
    _ ≤ C * ((1 + t) * Real.sqrt s) + C * (1 - r)⁻¹ * Real.sqrt s := by
        gcongr
    _ = (C * (1 + t) + C * (1 - r)⁻¹) * Real.sqrt s := by ring

/-- Closing term for `A_t_hilbertSchmidt_selfAdjoint_positive` from a shell
decomposition at every `s ∈ [0,t]`. -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive_of_shell_decomp
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t C : ℝ} (hC0 : 0 ≤ C)
    (ht : t ∈ profileTimeInterval T)
    (hdecomp : ∀ s ∈ Set.Icc (0 : ℝ) t, ShellKernelDecomp α f D.Φ s C) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hα2 : α < 2 := by
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  exact A_t_hilbertSchmidt_selfAdjoint_positive_of_kernel_autoJoint
    hα1 hαmax hbase hstrong D ht
    (shellKernelBound_of_shell_decomp hbase hα hα2 D hC0 ht hdecomp)

/-- Closing term for `sigma_sub_one_hilbertSchmidt` from a shell
decomposition at every `s ∈ [0,t]`. -/
theorem sigma_sub_one_hilbertSchmidt_of_shell_decomp
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t C : ℝ} (hC0 : 0 ≤ C)
    (ht : t ∈ profileTimeInterval T)
    (hdecomp : ∀ s ∈ Set.Icc (0 : ℝ) t, ShellKernelDecomp α f D.Φ s C) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hα2 : α < 2 := by
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  exact sigma_sub_one_hilbertSchmidt_of_kernel_autoJoint
    hα1 hαmax hbase hstrong D t ht
    (shellKernelBound_of_shell_decomp hbase hα hα2 D hC0 ht hdecomp)

end RieszChaos.ProofsB
