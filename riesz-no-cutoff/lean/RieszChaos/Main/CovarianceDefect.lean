module

public import RieszChaos.Main.ProcessData
public import RieszChaos.ProofsB.EqUClosing

/-! # The covariance defect `A_t` is Hilbert-Schmidt (`theo:process`), moved from `Main/ProcessData.lean` -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProduct InnerProductSpace ENNReal

set_option linter.style.haveILetI false

namespace RieszChaos

/-- **The covariance defect.** Under the
hypotheses of `theo:main`, `A_t = U_t^*U_t-I` is Hilbert–Schmidt,
self-adjoint, and `I + A_t = U_t^*U_t` is strictly positive. -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) :=
  ProofsB.A_t_closed hα1 hαmax hbase hstrong D ht

/-- Spectral resolutions are supplied separately from `LinearisedData` by
`A_t_hilbertSchmidt_selfAdjoint_positive` and the generic spectral theorem. -/
theorem exists_A_t_spectralResolution {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Nonempty (HasSpectralResolution (A_t D.Ufam t)) := by
  obtain ⟨hHS, hsa, hpos⟩ := A_t_hilbertSchmidt_selfAdjoint_positive
    hα1 hαmax hbase hstrong D ht
  exact exists_hasSpectralResolution _ hHS hsa hpos

end RieszChaos
