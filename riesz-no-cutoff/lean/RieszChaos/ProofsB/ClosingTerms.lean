module

public import RieszChaos.ProofsB.SigmaReduction
public import RieszChaos.Proofs.KernelHS

/-!
# Stage (3): closing terms for the covariance-defect Hilbert--Schmidt nodes

This module assembles the final closing terms for
`A_t_hilbertSchmidt_selfAdjoint_positive` and
`sigma_sub_one_hilbertSchmidt` from the single remaining analytic input
`IsHilbertSchmidt (D.Ufam t 0 - 1)` (`eq:U`), using the wrappers in
`RieszChaos.ProofsB.SigmaReduction`.

It also records the propagator-side analytic preparation needed to feed
`D.Ufam t 0` into the abstract Volterra theorem: norm boundedness and
interval integrability of `D.Tfam` on `profileTimeInterval T`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

universe u

section PropagatorBounds

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The generator family `D.Tfam` is uniformly bounded in operator norm on
`profileTimeInterval T = [0,T+1]` by continuity on a compact interval. -/
lemma Tfam_norm_bound (D : LinearisedData α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ‖D.Tfam s‖ ≤ M := by
  have hcont : ContinuousOn D.Tfam (Set.Icc (0 : ℝ) (T + 1)) := D.T_continuous
  obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn hcont
  exact ⟨max C 0, le_max_right _ _, fun s hs => (hC s hs).trans (le_max_left _ _)⟩

/-- `D.Tfam` is Bochner interval integrable on every subinterval of
`profileTimeInterval T`. -/
lemma intervalIntegrable_Tfam (D : LinearisedData α T f) {u v : ℝ}
    (hu : u ∈ profileTimeInterval T) (hv : v ∈ profileTimeInterval T) :
    IntervalIntegrable D.Tfam volume u v := by
  have hsub : Set.uIcc u v ⊆ profileTimeInterval T := Set.uIcc_subset_Icc hu hv
  have hcont : ContinuousOn D.Tfam (Set.uIcc u v) := D.T_continuous.mono hsub
  exact hcont.intervalIntegrable

/-- The diagonal identity `U_{s,s} = 1` on `profileTimeInterval T`. -/
lemma Ufam_self (D : LinearisedData α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    D.Ufam s s = 1 :=
  D.propagator.identity s hs

end PropagatorBounds

section ClosingWrappers

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Closing term for `A_t_hilbertSchmidt_selfAdjoint_positive` given the
single `eq:U` input `IsHilbertSchmidt (D.Ufam t 0 - 1)`. -/
theorem A_t_hilbertSchmidt_selfAdjoint_positive_of_eqU
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hU : IsHilbertSchmidt (D.Ufam t 0 - 1)) :
    IsHilbertSchmidt (A_t D.Ufam t) ∧ IsSelfAdjoint (A_t D.Ufam t) ∧
      IsStrictlyPositive (1 + A_t D.Ufam t) := by
  exact A_t_full_of_sub_one hα1 hαmax hbase hstrong D ht hU

/-- Closing term for `sigma_sub_one_hilbertSchmidt` given the single `eq:U`
input `IsHilbertSchmidt (D.Ufam t 0 - 1)`. -/
theorem sigma_sub_one_hilbertSchmidt_of_eqU
    (hα1 : 1 < α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f)
    (hstrong : shortProofThreshold ≤ α → StrongProfile α T f)
    (D : LinearisedData α T f) (t : ℝ) (ht : t ∈ profileTimeInterval T)
    (hU : IsHilbertSchmidt (D.Ufam t 0 - 1)) :
    IsHilbertSchmidt (centredSigmaOperator D t ht - 1) := by
  exact sigma_sub_one_hilbertSchmidt_of_sub_one hα1 hαmax hbase hstrong D t ht hU


/-- Degenerate-time case `t = 0` of `eq:U`: `U_{0,0} - 1 = 0`. -/
theorem eqU_hilbertSchmidt_at_zero (D : LinearisedData α T f)
    (h0 : (0 : ℝ) ∈ profileTimeInterval T) :
    IsHilbertSchmidt (D.Ufam 0 0 - 1) := by
  have hzero : D.Ufam 0 0 - 1 = 0 := by
    rw [D.propagator.identity 0 h0]
    simp
  rw [hzero]
  exact isHilbertSchmidt_zero

end ClosingWrappers

end RieszChaos.ProofsB
