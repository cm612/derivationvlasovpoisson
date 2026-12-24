module

public import RieszChaos.ProofsB.IndicatorShellBridge
public import RieszChaos.ProofsB.ShellNorm

/-!
# Conditional end-to-end chain from the `ShellVisitTimeBound` input

This glue file identifies the m12 indicator kernels with the m7 `ShellNorm`
definitions and derives `ShellKernelBound D t` (and hence both covariance
closing terms) from the single analytic input `ShellVisitTimeBound T f Φ`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

lemma m12RawKernel_eq_rawPulledBackKernel {Φ : ℝ → ℝ → Phase → Phase}
    (r : ℝ) (z z' : Phase) :
    m12RawKernel α f Φ r z z' = rawPulledBackKernel α f Φ r z z' := by
  simp [m12RawKernel, rawPulledBackKernel]

lemma m12RelDist_eq_relDistance {Φ : ℝ → ℝ → Phase → Phase} (r : ℝ)
    (p : Phase × Phase) :
    m12RelDist Φ r p = relDistance Φ r p := by
  simp [m12RelDist, relDistance, relPosition]

lemma m12ShellKernel_eq_dyadicShellKernel {Φ : ℝ → ℝ → Phase → Phase} (j : ℕ) :
    m12ShellKernel α f Φ j = dyadicShellKernel α f Φ j := by
  funext r z z'
  simp only [m12ShellKernel, dyadicShellKernel, shellCutKernel, m12ShellSet, shellSet,
    m12RelDist_eq_relDistance, m12RawKernel_eq_rawPulledBackKernel]

lemma m12FarKernel_eq_farCentring {Φ : ℝ → ℝ → Phase → Phase} :
    m12FarKernel α f Φ =
      fun r z z' => farCutKernel α f Φ r z z' + centringPulledBackKernel α f Φ r z z' := by
  funext r z z'
  simp only [m12FarKernel, farCutKernel, centringPulledBackKernel, m12FieldKernel,
    m12RawKernel_eq_rawPulledBackKernel, m12RelDist_eq_relDistance]
  ring

/-- The `ShellVisitTimeBound` input (double time integral of the pair visit
measure) implies `ShellKernelBound D t`. -/
theorem m12_shellKernelBound_of_visitTimeBound
    (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) (hα2 : α < 2)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hvisit : ShellVisitTimeBound T f D.Φ) :
    ShellKernelBound D t := by
  obtain ⟨Csh, hCsh0, hCsh⟩ :=
    dyadicShellKernel_timeIntegral_uniform (f := f) (T := T) (Φ := D.Φ)
      hbase D.frame hα hvisit
  obtain ⟨Cfar, hCfar0, hCfar⟩ :=
    farCentring_timeIntegratedKernel_bound (f := f) (T := T) (Φ := D.Φ)
      hbase hα D.frame ht
  refine m12_shellKernelBound_of_indicator_bounds hbase hα hα2 D hCsh0 hCfar0 ht ?_ ?_
  · intro j s hs
    have hsProf : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, ht.2]⟩
    have h := hCsh s hsProf j
    rw [m12ShellKernel_eq_dyadicShellKernel (α := α) (f := f) (Φ := D.Φ) j]
    exact h
  · intro s hs
    have h := hCfar s hs
    rw [m12FarKernel_eq_farCentring (α := α) (f := f) (Φ := D.Φ)]
    exact h

/-- Frozen `A_t` closing term from `ShellVisitTimeBound`. -/
theorem m12_A_t_hilbertSchmidt_selfAdjoint_positive_of_visitTimeBound
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hvisit : ShellVisitTimeBound T f D.Φ) :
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
    (m12_shellKernelBound_of_visitTimeBound hbase hα hα2 D ht hvisit)

/-- Frozen `sigma_sub_one` closing term from `ShellVisitTimeBound`. -/
theorem m12_sigma_sub_one_hilbertSchmidt_of_visitTimeBound
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hvisit : ShellVisitTimeBound T f D.Φ) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hα2 : α < 2 := by
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  exact sigma_sub_one_hilbertSchmidt_of_kernel_autoJoint
    hα1 hαmax hbase hstrong D t ht
    (m12_shellKernelBound_of_visitTimeBound hbase hα hα2 D ht hvisit)

set_option linter.unusedVariables false in
/-- Exact-hypothesis form of `shellKernelBound_proof` from the remaining
analytic input `ShellVisitTimeBound`. -/
theorem shellKernelBound_proof_of_visitTimeBound
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hvisit : ShellVisitTimeBound T f D.Φ) :
    ShellKernelBound D t := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hα2 : α < 2 := by
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  exact m12_shellKernelBound_of_visitTimeBound hbase hα hα2 D ht hvisit

end RieszChaos.ProofsB
