module

public import RieszChaos.ProofsB.ChainFromVisits
public import RieszChaos.ProofsB.VisitTimeBridge

/-!
# Unconditional closure of `eq:U` and the covariance defect

The analytic shell chain supplies `ShellVisitTimeBound` from a `BaseProfile`
and its Vlasov frame.  The indicator-shell bridge turns that into
`ShellKernelBound`; `EqUAssembly` then closes `U_t - I` and both covariance
statements.  No smooth-cutoff or shell hypothesis remains.
-/

@[expose] public section

namespace RieszChaos.ProofsB

open RieszChaos

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The shell bound, unconditionally from the frozen profile/frame inputs. -/
theorem shellKernelBound_closed
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α < 2)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ShellKernelBound D t :=
  m12_shellKernelBound_of_visitTimeBound hbase hα hα2 D ht
    (shellVisitTimeBound_of_visits (α := α) (T := T) (f := f) (Φ := D.Φ) hbase D.frame)

/-- `U_t - I` is Hilbert--Schmidt (`eq:U`, TeX 455--470). -/
theorem eqU_closed
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) (hα2 : α < 2)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (D.Ufam t 0 - 1) :=
  eqU_hilbertSchmidt_of_kernel_autoJoint hbase hα D ht
    (shellKernelBound_closed hbase hα hα2 D ht)

/-- Unconditional frozen covariance-defect closing term. -/
theorem A_t_closed
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) := by
  have hα : IsRieszExponent α := isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hα2 : α < 2 := by
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  exact A_t_hilbertSchmidt_selfAdjoint_positive_of_kernel_autoJoint
    hα1 hαmax hbase hstrong D ht (shellKernelBound_closed hbase hα hα2 D ht)

/-- Unconditional centred-covariance closing term. -/
theorem sigma_closed
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) := by
  have hα : IsRieszExponent α := isRieszExponent_of_le_maxSubcriticalAlpha hα1 hαmax
  have hα2 : α < 2 := by
    rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num at hαmax ⊢
    linarith
  exact sigma_sub_one_hilbertSchmidt_of_kernel_autoJoint
    hα1 hαmax hbase hstrong D t ht (shellKernelBound_closed hbase hα hα2 D ht)

/-- Both covariance conclusions in one package. -/
theorem covariance_nodes_closed
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    (IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
        IsStrictlyPositive (1 + A_t D.Ufam t)) ∧
      IsHilbertSchmidt (centredSigmaOperator D t ht - 1) :=
  ⟨A_t_closed hα1 hαmax hbase hstrong D ht,
    sigma_closed hα1 hαmax hbase hstrong D t ht⟩

end RieszChaos.ProofsB
