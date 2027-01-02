module

public import VPFPChaos.Tracking.Core.Flow.Fam
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A smooth cut-off with bounded derivatives

`trkCF_cut η = φ(r η) • η`, where `φ` is a bump function with inner radius `r`. It is the identity
on the unit ball, has norm at most the norm of its argument, has compact support, and all its
iterated derivatives are bounded.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core.Flow

open Set Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A fixed bump function on `V`. -/
noncomputable def trkCF_bump : ContDiffBump (0 : V) := default

/-- The cut-off: identity on the unit ball, with bounded support. -/
noncomputable def trkCF_cut (η : V) : V :=
  (trkCF_bump (V := V)) ((trkCF_bump (V := V)).rIn • η) • η

theorem trkCF_cut_contDiff : ContDiff ℝ (⊤ : ℕ∞) (trkCF_cut (V := V)) := by
  unfold trkCF_cut
  exact ((trkCF_bump (V := V)).contDiff.comp (contDiff_const.smul contDiff_id)).smul contDiff_id

theorem trkCF_cut_norm_le (η : V) : ‖trkCF_cut η‖ ≤ ‖η‖ := by
  unfold trkCF_cut
  rw [norm_smul, Real.norm_of_nonneg ((trkCF_bump (V := V)).nonneg)]
  exact mul_le_of_le_one_left (norm_nonneg _) (trkCF_bump (V := V)).le_one

theorem trkCF_cut_eq {η : V} (hη : ‖η‖ ≤ 1) : trkCF_cut η = η := by
  unfold trkCF_cut
  have hr : 0 < (trkCF_bump (V := V)).rIn := (trkCF_bump (V := V)).rIn_pos
  have hb : (trkCF_bump (V := V)) ((trkCF_bump (V := V)).rIn • η) = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  rw [hb, one_smul]

theorem trkCF_cut_hasCompactSupport : HasCompactSupport (trkCF_cut (V := V)) := by
  have hr : 0 < (trkCF_bump (V := V)).rIn := (trkCF_bump (V := V)).rIn_pos
  refine HasCompactSupport.intro (K := Metric.closedBall (0 : V) ((trkCF_bump (V := V)).rOut /
    (trkCF_bump (V := V)).rIn)) (isCompact_closedBall _ _) (fun x hx => ?_)
  rw [mem_closedBall_zero_iff, not_le] at hx
  have hbig : (trkCF_bump (V := V)).rOut ≤ dist ((trkCF_bump (V := V)).rIn • x) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    rw [div_lt_iff₀ hr] at hx
    linarith
  unfold trkCF_cut
  rw [(trkCF_bump (V := V)).zero_of_le_dist hbig, zero_smul]

/-- All iterated derivatives of the cut-off are bounded. -/
theorem trkCF_cut_bdd (m : ℕ) : ∃ C : ℝ, ∀ x : V, ‖iteratedFDeriv ℝ m (trkCF_cut (V := V)) x‖ ≤ C :=
  (trkCF_cut_contDiff.continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (trkCF_cut_hasCompactSupport.iteratedFDeriv m)

end VPFPChaos.Tracking.Core.Flow
