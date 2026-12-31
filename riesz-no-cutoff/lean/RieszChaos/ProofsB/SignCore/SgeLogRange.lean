module

public import RieszChaos.ProofsB.SignCore.SgeLogDet
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Bounded derivatives of the logarithmic determinant on the diagonal range -/
@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric
open scoped ContDiff

variable {κ : Type} [Fintype κ] [DecidableEq κ]

noncomputable def sgeDetFn (z : κ × κ → ℝ) : ℝ :=
  (Matrix.of (fun i j => z (i,j))).det

noncomputable def sgeLogFn (z : κ × κ → ℝ) : ℝ := Real.log (sgeDetFn z)

theorem sge_det_fn_smooth (κ : Type) [Fintype κ] [DecidableEq κ] :
    ContDiff ℝ ∞ (sgeDetFn (κ := κ)) := by
  apply contDiffOn_univ.mp
  unfold sgeDetFn
  simp only [Matrix.det_apply, Matrix.of_apply]
  refine ContDiffOn.sum (fun σ _ => ?_)
  simp only [Units.smul_def, zsmul_eq_mul]
  refine contDiffOn_const.mul ?_
  have h := contDiffOn_prod' (𝕜 := ℝ) (n := ∞) (t := (Finset.univ : Finset κ))
    (s := Set.univ) (f := fun i (z : κ × κ → ℝ) => z (σ i,i))
    (fun i _ => (ContinuousLinearMap.proj (σ i,i) : (κ × κ → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn)
  exact h.congr (fun x _ => by simp [Finset.prod_apply])

theorem sge_log_fn_at {z : κ × κ → ℝ} (hd : |sgeDetFn z - 1| ≤ 1/2) :
    ContDiffAt ℝ ∞ sgeLogFn z := by
  exact (sge_det_fn_smooth κ).contDiffAt.log (show sgeDetFn z ≠ 0 by
    linarith [(abs_le.mp hd).1])

theorem sge_log_fn_bound (κ : Type) [Fintype κ] [DecidableEq κ] (K : ℝ) (J : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ J, ∀ z : κ × κ → ℝ, ‖z‖ ≤ K → |sgeDetFn z - 1| ≤ 1/2 →
      ‖iteratedFDeriv ℝ j sgeLogFn z‖ ≤ C := by
  let S := closedBall (0 : κ × κ → ℝ) K ∩ {z | |sgeDetFn z - 1| ≤ 1/2}
  have hc : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le (((sge_det_fn_smooth κ).continuous.sub continuous_const).abs) continuous_const)
  have h (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j sgeLogFn) S :=
    fun z hz => ((sge_log_fn_at hz.2).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  choose C hC using fun j => hc.exists_bound_of_continuousOn (h j)
  refine ⟨∑ j ∈ Finset.range (J+1), |C j|, by positivity, ?_⟩
  intro j hj z hz hd
  exact (hC j z ⟨by simpa using hz, hd⟩).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_range.mpr (by omega))))

#print axioms sge_det_fn_smooth
#print axioms sge_log_fn_at
#print axioms sge_log_fn_bound
end RieszChaos.ProofsB
