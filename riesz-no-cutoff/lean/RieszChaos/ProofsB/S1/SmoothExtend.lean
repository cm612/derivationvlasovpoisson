module

public import RieszChaos.Estimates.SignDefsPart1
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Elementary bounds and flatness of `smoothExtend χ`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

lemma smoothExtend_eq_one_of_le_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ}
    (hr : r ≤ 1) : smoothExtend χ r = 1 := by
  rcases lt_or_eq_of_le hr with h | rfl
  · exact smoothExtend_eq_one hχ h
  · rw [smoothExtend, ite_eq_right (by norm_num : ¬ ((1 : ℝ) ≤ 0))]
    exact hχ.eq_one 1 zero_le_one le_rfl

lemma smoothExtend_eq_zero_of_two_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ}
    (hr : 2 ≤ r) : smoothExtend χ r = 0 := by
  have hrpos : 0 < r := lt_of_lt_of_le two_pos hr
  rw [smoothExtend_eq_chi hrpos]
  exact hχ.eq_zero r hr

lemma smoothExtend_nonneg {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (r : ℝ) :
    0 ≤ smoothExtend χ r := by
  unfold smoothExtend
  split_ifs with h
  · rw [hχ.eq_one 0 le_rfl (by norm_num)]
    norm_num
  · have hpos : 0 ≤ r := le_of_not_ge h
    exact hχ.nonneg hpos

lemma smoothExtend_le_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (r : ℝ) :
    smoothExtend χ r ≤ 1 := by
  unfold smoothExtend
  split_ifs with h
  · rw [hχ.eq_one 0 le_rfl (by norm_num)]
  · have hpos : 0 ≤ r := le_of_not_ge h
    exact hχ.le_one hpos

lemma smoothExtend_mem_Icc {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (r : ℝ) :
    smoothExtend χ r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨smoothExtend_nonneg hχ r, smoothExtend_le_one hχ r⟩

lemma deriv_smoothExtend_eq_zero_of_le_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r : ℝ} (hr : r ≤ 1) : deriv (smoothExtend χ) r = 0 := by
  have hmax : IsLocalMax (smoothExtend χ) r := by
    refine Filter.Eventually.of_forall (fun y => ?_)
    rw [smoothExtend_eq_one_of_le_one hχ hr]
    exact smoothExtend_le_one hχ y
  exact hmax.deriv_eq_zero

lemma deriv_smoothExtend_eq_zero_of_two_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {r : ℝ} (hr : 2 ≤ r) : deriv (smoothExtend χ) r = 0 := by
  have hmin : IsLocalMin (smoothExtend χ) r := by
    refine Filter.Eventually.of_forall (fun y => ?_)
    rw [smoothExtend_eq_zero_of_two_le hχ hr]
    exact smoothExtend_nonneg hχ y
  exact hmin.deriv_eq_zero

lemma contDiff_smoothExtend' {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothExtend χ) := contDiff_smoothExtend hχ

lemma continuous_deriv_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    Continuous (deriv (smoothExtend χ)) :=
  (contDiff_smoothExtend hχ).continuous_deriv (by simp)

lemma continuous_deriv2_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    Continuous (deriv (deriv (smoothExtend χ))) := by
  have h2 : ContDiff ℝ (2 : ℕ∞) (smoothExtend χ) :=
    (contDiff_smoothExtend hχ).of_le (by simp)
  have hd : ContDiff ℝ (1 : ℕ∞) (deriv (smoothExtend χ)) := ContDiff.deriv' h2
  exact hd.continuous_deriv (by simp)

lemma exists_bound_deriv_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |deriv (smoothExtend χ) r| ≤ C := by
  have hcont : Continuous (deriv (smoothExtend χ)) := continuous_deriv_smoothExtend hχ
  have hzero : ∀ r : ℝ, r ∉ Set.Icc (1 : ℝ) 2 → deriv (smoothExtend χ) r = 0 := by
    intro r hr
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
    rcases hr with h | h
    · exact deriv_smoothExtend_eq_zero_of_le_one hχ h.le
    · exact deriv_smoothExtend_eq_zero_of_two_le hχ h.le
  have hcomp : IsCompact (Set.Icc (1 : ℝ) 2) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  -- hM : ∀ x ∈ Icc 1 2, ‖deriv ... x‖ ≤ M
  refine ⟨max M 0, le_max_right _ _, fun r => ?_⟩
  by_cases hr : r ∈ Set.Icc (1 : ℝ) 2
  · have h := hM r hr
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left M 0)
  · rw [hzero r hr, abs_zero]
    exact le_max_right M 0

lemma exists_bound_deriv2_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, |deriv (deriv (smoothExtend χ)) r| ≤ C := by
  have hcont : Continuous (deriv (deriv (smoothExtend χ))) :=
    continuous_deriv2_smoothExtend hχ
  have hzero : ∀ r : ℝ, r ∉ Set.Icc (1 : ℝ) 2 →
      deriv (deriv (smoothExtend χ)) r = 0 := by
    intro r hr
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
    rcases hr with h | h
    · -- r < 1: deriv is zero on the open interval (r,1)
      have heq : deriv (smoothExtend χ) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds h] with y hy
        exact deriv_smoothExtend_eq_zero_of_le_one hχ hy.le
      rw [heq.deriv_eq, deriv_const]
    · -- 2 < r
      have heq : deriv (smoothExtend χ) =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds h] with y hy
        exact deriv_smoothExtend_eq_zero_of_two_le hχ hy.le
      rw [heq.deriv_eq, deriv_const]
  have hcomp : IsCompact (Set.Icc (1 : ℝ) 2) := isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun r => ?_⟩
  by_cases hr : r ∈ Set.Icc (1 : ℝ) 2
  · have h := hM r hr
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left M 0)
  · rw [hzero r hr, abs_zero]
    exact le_max_right M 0


lemma differentiableAt_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (r : ℝ) :
    DifferentiableAt ℝ (smoothExtend χ) r := by
  have h1 : ContDiff ℝ (1 : ℕ∞) (smoothExtend χ) :=
    (contDiff_smoothExtend hχ).of_le (by simp)
  exact h1.differentiable (by simp) r

lemma differentiableAt_deriv_smoothExtend {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (r : ℝ) :
    DifferentiableAt ℝ (deriv (smoothExtend χ)) r := by
  have h2 : ContDiff ℝ (2 : ℕ∞) (smoothExtend χ) :=
    (contDiff_smoothExtend hχ).of_le (by simp)
  have hd : ContDiff ℝ (1 : ℕ∞) (deriv (smoothExtend χ)) := ContDiff.deriv' h2
  exact hd.differentiable (by simp) r

end RieszChaos
