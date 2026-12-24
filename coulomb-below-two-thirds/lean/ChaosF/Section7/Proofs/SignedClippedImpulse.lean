module

public import ChaosF.Section7.RestartDefs

@[expose] public section
namespace ChaosF.S7
open MeasureTheory S6

theorem signed_rproj_norm (T : ℝ) (hT : 0 ≤ T) (z : Phase) :
    ‖rproj T z‖ = min T ‖z‖ := by
  by_cases hz : z = 0
  · simp [hz,rproj,min_eq_right hT]
  · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hd : 0 ≤ T / ‖z‖ := div_nonneg hT hzn.le
    rw [rproj,norm_smul,Real.norm_of_nonneg (le_min zero_le_one hd)]
    by_cases h : T ≤ ‖z‖
    · rw [min_eq_right ((div_le_one hzn).mpr h),min_eq_left h]
      field_simp
    · have h' := le_of_not_ge h
      rw [min_eq_left ((le_div_iff₀ hzn).mpr (by simpa using h')),one_mul,min_eq_right h']

/-- The linear continuation of the square is the quadratic penalty used
for the second impulse moment. It agrees with the square up to the
projection radius. -/
noncomputable def signedHuber (T r : ℝ) : ℝ :=
  if r ≤ T then r^2 else 2*T*r-T^2

theorem signed_huber_bounds (T r : ℝ) (hT : 0 ≤ T) (hr : 0 ≤ r) :
    (min T r)^2 ≤ signedHuber T r ∧ signedHuber T r ≤ r^2 := by
  unfold signedHuber
  split_ifs with hh
  · rw [min_eq_right hh]
    exact ⟨le_rfl,le_rfl⟩
  · have htr : T ≤ r := le_of_not_ge hh
    rw [min_eq_left htr]
    constructor
    · nlinarith [mul_nonneg hT (sub_nonneg.mpr htr)]
    · nlinarith [sq_nonneg (r-T)]

theorem signed_huber_lipschitz_radial (T r s : ℝ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |signedHuber T r - signedHuber T s| ≤ (2*T)*|r-s| := by
  wlog h : s ≤ r generalizing r s with ih
  · rw [abs_sub_comm (signedHuber T r),abs_sub_comm r]
    exact ih s r hs hr (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  unfold signedHuber
  apply abs_le.mpr
  by_cases hrT : r ≤ T
  · have hsT := h.trans hrT
    simp only [if_pos hrT,if_pos hsT]
    have hz := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hr hs)
    have hl := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*T-(r+s) by linarith)
    constructor <;> nlinarith
  · by_cases hsT : s ≤ T
    · simp only [if_neg hrT,if_pos hsT]
      have hrt : T ≤ r := le_of_not_ge hrT
      have hh := mul_nonneg (sub_nonneg.mpr hrt) hT
      have hh' := mul_nonneg (sub_nonneg.mpr hsT) (add_nonneg hT hs)
      constructor <;> nlinarith [sq_nonneg (T-s)]
    · simp only [if_neg hrT,if_neg hsT]
      constructor <;> nlinarith [mul_nonneg hT (sub_nonneg.mpr h)]

theorem signed_huber_lipschitz (T : ℝ) (hT : 0 ≤ T) (x y : Phase) :
    |signedHuber T ‖x‖-signedHuber T ‖y‖| ≤ 2*T*‖x-y‖ := by
  exact (signed_huber_lipschitz_radial T _ _ hT (norm_nonneg _) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity))

end ChaosF.S7
