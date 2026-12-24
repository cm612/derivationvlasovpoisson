module

public import ChaosF.Section7.Proofs.SignedClippedImpulse
public import Mathlib.Analysis.Convex.Function

@[expose] public section
namespace ChaosF.S7
open Set

/-- The clipping penalty is the value at its optimizing slope, and
all smaller slopes provide supporting convex minorants. -/
theorem signed_huber_support (T r s : ℝ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hs : s∈Icc (0:ℝ) T) :
    2*s*r-s^2 ≤ signedHuber T r ∧
      signedHuber T r = 2*(min T r)*r-(min T r)^2 := by
  unfold signedHuber
  split_ifs with h
  · rw [min_eq_right h]
    constructor
    · nlinarith [sq_nonneg (r-s)]
    · ring
  · rw [min_eq_left (le_of_not_ge h)]
    refine ⟨?_,rfl⟩
    nlinarith [sq_nonneg (T-s),mul_nonneg (sub_nonneg.mpr hs.2)
      (sub_nonneg.mpr (le_of_not_ge h))]

theorem signed_huber_convex (T : ℝ) (hT : 0 ≤ T) :
    ConvexOn ℝ univ (fun z : Phase => signedHuber T ‖z‖) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let r := ‖a • x+b • y‖
  let s := min T r
  have hr : 0 ≤ r := norm_nonneg _
  have hs : s∈Icc (0:ℝ) T := ⟨le_min hT hr,min_le_left _ _⟩
  have h₁ := (signed_huber_support T ‖x‖ s hT (norm_nonneg _) hs).1
  have h₂ := (signed_huber_support T ‖y‖ s hT (norm_nonneg _) hs).1
  have h₃ := (signed_huber_support T r s hT hr hs).2
  have hn : r ≤ a*‖x‖+b*‖y‖ := by
    unfold r
    simpa only [norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] using norm_add_le (a • x) (b • y)
  change signedHuber T r ≤ a*signedHuber T ‖x‖+b*signedHuber T ‖y‖
  change signedHuber T r = 2*s*r-s^2 at h₃
  rw [h₃]
  calc
    _ ≤ 2*s*(a*‖x‖+b*‖y‖)-s^2 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hn (by have := hs.1; positivity)) _
    _ = a*(2*s*‖x‖-s^2)+b*(2*s*‖y‖-s^2) := by
      linear_combination s^2 * hab
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)

theorem signed_huber_continuous (T : ℝ) :
    Continuous (fun z : Phase => signedHuber T ‖z‖) := by
  have he (r : ℝ) : signedHuber T r = (min T r)^2+2*T*max 0 (r-T) := by
    unfold signedHuber
    split_ifs with hh
    · rw [min_eq_right hh,max_eq_left (sub_nonpos.mpr hh)]
      ring
    · have hl := le_of_not_ge hh
      rw [min_eq_left hl,max_eq_right (sub_nonneg.mpr hl)]
      ring
  simp_rw [he]
  fun_prop

end ChaosF.S7
