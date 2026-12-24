module

public import RieszChaos.ProofsB.SigmaReduction
public import RieszChaos.ProofsB.HSVolterra
public import RieszChaos.ProofsB.ClosingTerms
public import RieszChaos.ProofsB.KernelNorm
public import RieszChaos.ProofsB.TimeIntegralKernel
public import RieszChaos.ProofsB.PulledBackJointIntegrable
public import RieszChaos.Proofs.KernelHS

/-!
# Stage (3): assembling `eq:U` and the frozen covariance closing terms

This module gives the exact interface between the analytic shell estimate
(Stage 1, `ProofsB/ShellHS.lean`), the abstract Volterra theorem (Stage 2,
`ProofsB/HSVolterra.lean`), and the frozen covariance nodes.

The operator-level shell hypothesis is `ShellHSBound D t`:
`‖∫_0^s T_r dr‖_HS ≤ C √s` for all `s ∈ [0,t]`.  It is the exact hypothesis
consumed by `hsvolterra_isLinearisedPropagator_sub_one_sqrt`.

The kernel-level version `ShellKernelBound D t` (together with the explicit
joint integrability hypothesis `ShellJointIntegrability D t`) is converted into
`ShellHSBound D t` using `representsIntegralOperator_intervalIntegral_pulledBack`
and `hsNorm_le_kernelHSNorm_of_representsIntegralOperator`.

No claim is made here that `ShellHSBound` is proved: that is the remaining
analytic shell input of TeX 383--455.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Operator-level shell hypothesis needed by the Volterra step: the primitive
`∫_0^s T_r dr` is Hilbert--Schmidt with `C√s` bound for every `s ∈ [0,t]`. -/
def ShellHSBound (D : LinearisedData α T f) (t : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) t,
    ∃ h : IsHilbertSchmidt (∫ r in (0 : ℝ)..s, D.Tfam r),
      hsNorm (∫ r in (0 : ℝ)..s, D.Tfam r) h ≤ C * Real.sqrt s

/-- Kernel-level shell hypothesis: the pointwise time-integrated pulled-back
kernels are Hilbert--Schmidt with `C√s` kernel norm bound. -/
def ShellKernelBound (D : LinearisedData α T f) (t : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) t,
    IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s) ∧
    kernelHSNorm (vlasovMeasure f 0)
      (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s) ≤ C * Real.sqrt s

/-- Explicit joint integrability on `[0,s] × (Phase × Phase)` needed to swap
the time integral and the two space integrals. -/
def ShellJointIntegrability (D : LinearisedData α T f) (t : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ f' g' : Lp ℝ 2 (vlasovMeasure f 0),
    Integrable (fun q : ℝ × (Phase × Phase) =>
      pulledBackKernel α f D.Φ q.1 q.2.1 q.2.2 *
        (f' : Phase → ℝ) q.2.2 * (g' : Phase → ℝ) q.2.1)
      ((volume.restrict (Set.uIoc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))

/-- Kernel-level shell bound + joint integrability imply the operator-level
shell bound, via the time-integral kernel representation and the quantitative
kernel-to-operator norm comparison. -/
theorem shellHSBound_of_kernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hK : ShellKernelBound D t) (hJ : ShellJointIntegrability D t) :
    ShellHSBound D t := by
  obtain ⟨C, hC0, hKB⟩ := hK
  have ht0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  refine ⟨C, hC0, fun s hs => ?_⟩
  have hsProf : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.1, hs.2, ht.2]⟩
  have hrep : RepresentsIntegralOperator
      (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s)
      (∫ r in (0 : ℝ)..s, D.Tfam r) :=
    representsIntegralOperator_intervalIntegral_pulledBack hbase hα D.frame
      D.T_continuous D.propagator.represents ht0 hsProf hs.1
      (fun f' g' => hJ s hs f' g') (hKB s hs).1
  have hHS : IsHilbertSchmidt (∫ r in (0 : ℝ)..s, D.Tfam r) :=
    isHilbertSchmidt_of_representsIntegralOperator_proof (hKB s hs).1 hrep
  refine ⟨hHS, ?_⟩
  refine (hsNorm_le_kernelHSNorm_of_representsIntegralOperator
    (hKB s hs).1 hrep hHS).trans (hKB s hs).2

/-- `eq:U` from the operator-level shell bound: apply Stage 2 (`HSVolterra`)
to the propagator `D.Ufam · 0` on `[0,t]`. -/
theorem eqU_hilbertSchmidt_of_shell (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (hShell : ShellHSBound D t) :
    IsHilbertSchmidt (D.Ufam t 0 - 1) := by
  obtain ⟨C, hC0, hFB⟩ := hShell
  have hI : Set.Icc (0 : ℝ) t ⊆ profileTimeInterval T := by
    intro r hr
    exact ⟨hr.1, hr.2.trans ht.2⟩
  obtain ⟨M, hM0, hM⟩ := Tfam_norm_bound D
  have hM' : ∀ r ∈ Set.Icc (0 : ℝ) t, ‖D.Tfam r‖ ≤ M :=
    fun r hr => hM r (hI hr)
  exact (hsvolterra_isLinearisedPropagator_sub_one_sqrt
    (μ := vlasovMeasure f 0) ht.1 hI D.propagator
    (D.T_continuous.mono hI) hM' hC0 hFB).choose

/-- `eq:U` from the kernel-level shell bound and joint integrability. -/
theorem eqU_hilbertSchmidt_of_kernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hK : ShellKernelBound D t) (hJ : ShellJointIntegrability D t) :
    IsHilbertSchmidt (D.Ufam t 0 - 1) :=
  eqU_hilbertSchmidt_of_shell D ht (shellHSBound_of_kernel hbase hα D ht hK hJ)

/-- Closing term for `A_t_hilbertSchmidt_selfAdjoint_positive` directly from
the operator-level shell interface. -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive_of_shell
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hShell : ShellHSBound D t) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) :=
  A_t_hilbertSchmidt_selfAdjoint_positive_of_eqU hα1 hαmax hbase hstrong D ht
    (eqU_hilbertSchmidt_of_shell D ht hShell)

/-- Closing term for `sigma_sub_one_hilbertSchmidt` directly from the
operator-level shell interface. -/
theorem sigma_sub_one_hilbertSchmidt_of_shell
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T)
    (hShell : ShellHSBound D t) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) :=
  sigma_sub_one_hilbertSchmidt_of_eqU hα1 hαmax hbase hstrong D t ht
    (eqU_hilbertSchmidt_of_shell D ht hShell)

/-- Closing term for `A_t_hilbertSchmidt_selfAdjoint_positive` directly from
the kernel-level shell bound and joint integrability. -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive_of_kernel
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hK : ShellKernelBound D t) (hJ : ShellJointIntegrability D t) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  exact A_t_hilbertSchmidt_selfAdjoint_positive_of_shell hα1 hαmax hbase hstrong D ht
    (shellHSBound_of_kernel hbase hα D ht hK hJ)

/-- Closing term for `sigma_sub_one_hilbertSchmidt` directly from the
kernel-level shell bound and joint integrability. -/
theorem sigma_sub_one_hilbertSchmidt_of_kernel
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T)
    (hK : ShellKernelBound D t) (hJ : ShellJointIntegrability D t) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  exact sigma_sub_one_hilbertSchmidt_of_shell hα1 hαmax hbase hstrong D t ht
    (shellHSBound_of_kernel hbase hα D ht hK hJ)


/-- Kernel-level shell bound including the representation of the operator
time integral by the time-integrated kernel (the form in which Stage 1 can
deliver the shell estimate). -/
def ShellKernelRepresentedBound (D : LinearisedData α T f) (t : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) t,
    IsHilbertSchmidtKernel (vlasovMeasure f 0)
        (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s) ∧
      kernelHSNorm (vlasovMeasure f 0)
          (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s) ≤ C * Real.sqrt s ∧
      RepresentsIntegralOperator
        (timeIntegratedKernel (pulledBackKernel α f D.Φ) 0 s)
        (∫ r in (0 : ℝ)..s, D.Tfam r)

/-- Kernel-level shell bound with representation implies the operator-level
shell bound `ShellHSBound`. -/
theorem shellHSBound_of_kernel_represented (D : LinearisedData α T f) {t : ℝ}
    (hK : ShellKernelRepresentedBound D t) : ShellHSBound D t := by
  obtain ⟨C, hC0, hKB⟩ := hK
  refine ⟨C, hC0, fun s hs => ?_⟩
  obtain ⟨hKint, hbound, hrep⟩ := hKB s hs
  have hHS : IsHilbertSchmidt (∫ r in (0 : ℝ)..s, D.Tfam r) :=
    isHilbertSchmidt_of_representsIntegralOperator_proof hKint hrep
  refine ⟨hHS, ?_⟩
  exact (hsNorm_le_kernelHSNorm_of_representsIntegralOperator hKint hrep hHS).trans hbound

/-- `eq:U` from a kernel-level shell bound with representation. -/
theorem eqU_hilbertSchmidt_of_kernel_represented (D : LinearisedData α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hK : ShellKernelRepresentedBound D t) :
    IsHilbertSchmidt (D.Ufam t 0 - 1) :=
  eqU_hilbertSchmidt_of_shell D ht (shellHSBound_of_kernel_represented D hK)

/-- Frozen `A_t` closing term from a kernel-level shell bound with
representation. -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive_of_kernel_represented
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hK : ShellKernelRepresentedBound D t) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) :=
  A_t_hilbertSchmidt_selfAdjoint_positive_of_shell hα1 hαmax hbase hstrong D ht
    (shellHSBound_of_kernel_represented D hK)

/-- Frozen `sigma_sub_one` closing term from a kernel-level shell bound with
representation. -/
theorem sigma_sub_one_hilbertSchmidt_of_kernel_represented
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T)
    (hK : ShellKernelRepresentedBound D t) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) :=
  sigma_sub_one_hilbertSchmidt_of_shell hα1 hαmax hbase hstrong D t ht
    (shellHSBound_of_kernel_represented D hK)



/-- Two-parameter kernel-level shell bound on the whole profile interval
(the form in which `ProofsB/ShellHS.lean` can state the TeX `eq:primitive`
estimate). -/
def ShellKernelAllPairsBound (D : LinearisedData α T f) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ u ∈ profileTimeInterval T, ∀ v ∈ profileTimeInterval T,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (pulledBackKernel α f D.Φ) u v) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (pulledBackKernel α f D.Φ) u v) ≤
          C * Real.sqrt |v - u| ∧
        RepresentsIntegralOperator
          (timeIntegratedKernel (pulledBackKernel α f D.Φ) u v)
          (∫ s in u..v, D.Tfam s)

/-- Restriction of a two-parameter shell kernel bound to `[0,t]` yields
`ShellKernelRepresentedBound D t`. -/
theorem shellKernelRepresentedBound_of_all_pairs (D : LinearisedData α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (H : ShellKernelAllPairsBound D) :
    ShellKernelRepresentedBound D t := by
  obtain ⟨C, hC0, hC⟩ := H
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  refine ⟨C, hC0, fun s hs => ?_⟩
  have hsmem : s ∈ profileTimeInterval T :=
    ⟨hs.1, le_trans hs.2 ht.2⟩
  obtain ⟨hK, hbound, hrep⟩ := hC 0 h0mem s hsmem
  refine ⟨hK, ?_, hrep⟩
  simpa only [sub_zero, abs_of_nonneg hs.1] using hbound



/-- `eq:U` from the two-parameter kernel-level shell bound. -/
theorem eqU_hilbertSchmidt_of_all_pairs (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (H : ShellKernelAllPairsBound D) :
    IsHilbertSchmidt (D.Ufam t 0 - 1) :=
  eqU_hilbertSchmidt_of_kernel_represented D ht
    (shellKernelRepresentedBound_of_all_pairs D ht H)

/-- Frozen `A_t` closing term from the two-parameter kernel-level shell
bound. -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive_of_all_pairs
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (H : ShellKernelAllPairsBound D) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) :=
  A_t_hilbertSchmidt_selfAdjoint_positive_of_kernel_represented
    hα1 hαmax hbase hstrong D ht
    (shellKernelRepresentedBound_of_all_pairs D ht H)

/-- Frozen `sigma_sub_one` closing term from the two-parameter kernel-level
shell bound. -/
theorem sigma_sub_one_hilbertSchmidt_of_all_pairs
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T)
    (H : ShellKernelAllPairsBound D) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) :=
  sigma_sub_one_hilbertSchmidt_of_kernel_represented
    hα1 hαmax hbase hstrong D t ht
    (shellKernelRepresentedBound_of_all_pairs D ht H)



/-- Two-parameter operator-level shell bound on the whole profile interval. -/
def ShellOperatorAllPairsBound (D : LinearisedData α T f) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ u ∈ profileTimeInterval T, ∀ v ∈ profileTimeInterval T,
      ∃ h : IsHilbertSchmidt (∫ s in u..v, D.Tfam s),
        hsNorm (∫ s in u..v, D.Tfam s) h ≤ C * Real.sqrt |v - u|

/-- Restriction of the two-parameter operator-level shell bound to `[0,t]`
gives `ShellHSBound D t`. -/
theorem shellHSBound_of_all_pairs (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) (H : ShellOperatorAllPairsBound D) :
    ShellHSBound D t := by
  obtain ⟨C, hC0, hC⟩ := H
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  refine ⟨C, hC0, fun s hs => ?_⟩
  have hsmem : s ∈ profileTimeInterval T :=
    ⟨hs.1, le_trans hs.2 ht.2⟩
  obtain ⟨h, hbound⟩ := hC 0 h0mem s hsmem
  refine ⟨h, ?_⟩
  simpa only [sub_zero, abs_of_nonneg hs.1] using hbound

/-- `eq:U` from the two-parameter operator-level shell bound. -/
theorem eqU_hilbertSchmidt_of_all_pairs_operator (D : LinearisedData α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (H : ShellOperatorAllPairsBound D) :
    IsHilbertSchmidt (D.Ufam t 0 - 1) :=
  eqU_hilbertSchmidt_of_shell D ht (shellHSBound_of_all_pairs D ht H)

/-- Frozen `A_t` closing term from the two-parameter operator-level shell
bound. -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive_of_all_pairs_operator
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (H : ShellOperatorAllPairsBound D) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) :=
  A_t_hilbertSchmidt_selfAdjoint_positive_of_shell hα1 hαmax hbase hstrong D ht
    (shellHSBound_of_all_pairs D ht H)

/-- Frozen `sigma_sub_one` closing term from the two-parameter operator-level
shell bound. -/
theorem sigma_sub_one_hilbertSchmidt_of_all_pairs_operator
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T)
    (H : ShellOperatorAllPairsBound D) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) :=
  sigma_sub_one_hilbertSchmidt_of_shell hα1 hαmax hbase hstrong D t ht
    (shellHSBound_of_all_pairs D ht H)



/-- Uniform Schur bounds, joint measurability and `UniformSchurIntegrable`
discharge `ShellJointIntegrability` from `BaseProfile`, `IsRieszExponent` and
the Vlasov frame alone. -/
theorem shellJointIntegrability_of_frame (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) (D : LinearisedData α T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    ShellJointIntegrability D t := by
  intro s hs f' g'
  have h0Prof : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have hsProf : s ∈ profileTimeInterval T :=
    ⟨hs.1, by linarith [hs.2, ht.2]⟩
  exact pulledBackKernel_jointIntegrable hbase hα D.frame hs.1 h0Prof hsProf f' g'

/-- `eq:U` from `ShellKernelBound` with no joint-integrability hypothesis:
the joint integrability is automatic for the Vlasov frame. -/
theorem eqU_hilbertSchmidt_of_kernel_autoJoint
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hK : ShellKernelBound D t) :
    IsHilbertSchmidt (D.Ufam t 0 - 1) :=
  eqU_hilbertSchmidt_of_kernel hbase hα D ht hK
    (shellJointIntegrability_of_frame hbase hα D ht)

/-- Frozen `A_t` closing term from `ShellKernelBound` with automatic joint
integrability. -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive_of_kernel_autoJoint
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hK : ShellKernelBound D t) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  exact A_t_hilbertSchmidt_selfAdjoint_positive_of_kernel hα1 hαmax hbase hstrong D ht hK
    (shellJointIntegrability_of_frame hbase hα D ht)

/-- Frozen `sigma_sub_one` closing term from `ShellKernelBound` with automatic
joint integrability. -/
theorem sigma_sub_one_hilbertSchmidt_of_kernel_autoJoint
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T)
    (hK : ShellKernelBound D t) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) := by
  have hα : IsRieszExponent α :=
    isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  exact sigma_sub_one_hilbertSchmidt_of_kernel hα1 hαmax hbase hstrong D t ht hK
    (shellJointIntegrability_of_frame hbase hα D ht)


end RieszChaos.ProofsB
