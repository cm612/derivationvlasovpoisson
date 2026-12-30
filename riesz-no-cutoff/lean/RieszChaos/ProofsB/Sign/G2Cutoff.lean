module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# G2: a genuine smooth cutoff for the regularised inverse

TeX 1761–1801 regularises the inverse `A₀⁻¹` smoothly away from `det A₀ = 1`
by the cofactor formula `cut (det A₀) • adj A₀`.  The previous G2 interface
used a global hypothesis `cut t = t⁻¹` for every `t` (the `hcut` shortcut),
which is not a genuine cutoff away from the good event.

This module constructs a genuine cutoff `cutRecip : ℝ → ℝ`: it is smooth on
all of `ℝ`, equals `t⁻¹` on the closed ball `|t - 1| ≤ 1/2` around the good
determinant `1`, vanishes for `|t - 1| ≥ 3/4`, and has compact support with
uniformly bounded iterated derivatives.
-/

@[expose] public section

open Filter Set Metric
open scoped Topology BigOperators

namespace RieszChaos.ProofsB.G2Gen

/-- The bump around `t = 1` used to build the reciprocal cutoff: equal to `1`
on `[1/2, 3/2]` and supported in `(1/4, 7/4)`. -/
noncomputable def recipBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

/-- The genuine smooth reciprocal cutoff: `t ↦ recipBump t * t⁻¹`.  It equals
`t⁻¹` near `1` and is supported strictly away from `0`. -/
noncomputable def cutRecip (t : ℝ) : ℝ := recipBump t * t⁻¹

lemma cutRecip_eq_inv {t : ℝ} (ht : |t - 1| ≤ (1 / 2 : ℝ)) :
    cutRecip t = t⁻¹ := by
  have hmem : t ∈ closedBall (1 : ℝ) recipBump.rIn := by
    simpa [recipBump, mem_closedBall, Real.dist_eq] using ht
  rw [cutRecip, recipBump.one_of_mem_closedBall hmem, one_mul]

lemma cutRecip_eq_zero {t : ℝ} (ht : (3 / 4 : ℝ) ≤ |t - 1|) :
    cutRecip t = 0 := by
  have hdist : recipBump.rOut ≤ dist t 1 := by
    simpa [recipBump, Real.dist_eq] using ht
  rw [cutRecip, recipBump.zero_of_le_dist hdist, zero_mul]

/-- `cutRecip` is smooth of every finite order on the whole line, even at
`t = 0`, where it is eventually zero. -/
theorem cutRecip_contDiff (n : ℕ∞) : ContDiff ℝ n cutRecip := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have hcont : ContinuousAt (fun x : ℝ => |x - 1|) 0 := by fun_prop
    have hgt : (3 / 4 : ℝ) < |(0 : ℝ) - 1| := by norm_num
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), (3 / 4 : ℝ) ≤ |x - 1| :=
      hcont.eventually (Ici_mem_nhds hgt)
    have hzero : cutRecip =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [hev] with x hx
      exact cutRecip_eq_zero hx
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero
  · have hb : ContDiffAt ℝ n recipBump t := recipBump.contDiff.contDiffAt
    have hi : ContDiffAt ℝ n (fun x : ℝ => x⁻¹) t := contDiffAt_inv ℝ ht
    exact hb.mul hi

lemma recipBump_support_subset :
    Function.support recipBump ⊆ closedBall (1 : ℝ) (3 / 4 : ℝ) := by
  intro t ht
  have hmem : t ∈ ball (1 : ℝ) recipBump.rOut := by
    rwa [← recipBump.support_eq]
  simpa [recipBump, mem_ball, mem_closedBall, Real.dist_eq] using le_of_lt hmem

lemma recipBump_eventually_zero_of_far {t : ℝ} (ht : (3 / 4 : ℝ) < |t - 1|) :
    ∀ᶠ x in 𝓝 t, recipBump x = 0 := by
  have hcont : ContinuousAt (fun x : ℝ => |x - 1|) t := by fun_prop
  have hev : ∀ᶠ x in 𝓝 t, (3 / 4 : ℝ) ≤ |x - 1| := hcont.eventually (Ici_mem_nhds ht)
  filter_upwards [hev] with x hx
  have hx' : recipBump.rOut ≤ dist x 1 := by
    simpa [recipBump, Real.dist_eq] using hx
  exact recipBump.zero_of_le_dist hx'

/-- The support of `cutRecip` is contained in `[1/4, 7/4]`. -/
lemma cutRecip_support_subset :
    Function.support cutRecip ⊆ closedBall (1 : ℝ) (3 / 4 : ℝ) := by
  intro t ht
  by_contra hnot
  rw [mem_closedBall, not_le, Real.dist_eq] at hnot
  exact ht (cutRecip_eq_zero hnot.le)

lemma cutRecip_tsupport_subset :
    tsupport cutRecip ⊆ closedBall (1 : ℝ) (3 / 4 : ℝ) :=
  closure_minimal cutRecip_support_subset isClosed_closedBall

lemma cutRecip_hasCompactSupport : HasCompactSupport cutRecip := by
  rw [HasCompactSupport]
  exact (isCompact_closedBall (1 : ℝ) (3 / 4)).of_isClosed_subset isClosed_closure
    cutRecip_tsupport_subset

/-- Uniform bounds for all iterated derivatives of the genuine cutoff. -/
lemma cutRecip_exists_bound_iteratedFDeriv (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i ≤ m, ∀ t : ℝ, ‖iteratedFDeriv ℝ i cutRecip t‖ ≤ C := by
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) cutRecip := cutRecip_contDiff ⊤
  exact cutRecip_hasCompactSupport.exists_bound_iteratedFDeriv hsmooth m

/-- Uniform bound for the cutoff values. -/
lemma cutRecip_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |cutRecip t| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := cutRecip_exists_bound_iteratedFDeriv 0
  refine ⟨C, hC0, fun t => ?_⟩
  have h := hC 0 le_rfl t
  rw [norm_iteratedFDeriv_zero] at h
  simpa [Real.norm_eq_abs] using h

/-- The first derivative of `cutRecip` is uniformly bounded. -/
lemma cutRecip_exists_bound_deriv :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |deriv cutRecip t| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := cutRecip_exists_bound_iteratedFDeriv 1
  refine ⟨C, hC0, fun t => ?_⟩
  have h := hC 1 le_rfl t
  have h1 : |deriv cutRecip t| ≤ ‖fderiv ℝ cutRecip t‖ := by
    have hder : deriv cutRecip t = fderiv ℝ cutRecip t (1 : ℝ) :=
      fderiv_apply_one_eq_deriv.symm
    rw [hder]
    simpa [Real.norm_eq_abs] using
      (ContinuousLinearMap.le_opNorm (fderiv ℝ cutRecip t) (1 : ℝ))
  have h2 : ‖fderiv ℝ cutRecip t‖ = ‖iteratedFDeriv ℝ 1 cutRecip t‖ := by
    rw [norm_iteratedFDeriv_one]
  calc |deriv cutRecip t| ≤ ‖fderiv ℝ cutRecip t‖ := h1
    _ ≤ C := by rw [h2]; exact h

end RieszChaos.ProofsB.G2Gen
