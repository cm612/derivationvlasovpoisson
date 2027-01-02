module

public import VPFPChaos.Tracking.H4.Close.Defs

/-!
# H4 weight, time factor `λ`

Facts about `trkH4c_lamExt lam0`: it is smooth and positive on `ℝ`, for `s ≥ 0` it equals
`lam0 / (1 + 64 lam0 s)` and satisfies `λ' = -64 λ²`, and it is bounded below on `[0,T]`.

Main declarations: `trkH4w_lam_contDiff`, `trkH4w_lam_pos`, `trkH4w_lam_formula`,
`trkH4w_lam_hasDerivAt`, `trkH4w_lam_ge`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open Set

/-- The smooth transition has zero derivative on `[1, ∞)`, at `x = 1` included. -/
lemma trkH4w_st_hasDerivAt_ge {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt Real.smoothTransition 0 x := by
  rcases eq_or_lt_of_le hx with h1 | h1
  · -- the endpoint `x = 1`: the derivative within `Ici 1` is `0`, and it is the derivative
    subst h1
    have hd : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition 1) 1 :=
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
        (by simp)).differentiableAt.hasDerivAt
    have hc : HasDerivWithinAt Real.smoothTransition 0 (Ici 1) 1 :=
      (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr
        (fun y hy => Real.smoothTransition.one_of_one_le hy)
        (Real.smoothTransition.one_of_one_le le_rfl)
    have heq : deriv Real.smoothTransition 1 = 0 :=
      (uniqueDiffWithinAt_Ici 1).eq_deriv _ hd.hasDerivWithinAt hc
    rw [← heq]
    exact hd
  · have hc : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x 1
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h1] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)

/-- `s · smoothTransition (1 + 128 lam0 s) ≥ -1/(128 lam0)` for `lam0 > 0`. -/
lemma trkH4w_sST_ge {lam0 : ℝ} (hl : 0 < lam0) (s : ℝ) :
    -(1 / (128 * lam0)) ≤ s * Real.smoothTransition (1 + 128 * lam0 * s) := by
  rcases le_or_gt 0 s with hs | hs
  · have h0 : 0 ≤ s * Real.smoothTransition (1 + 128 * lam0 * s) :=
      mul_nonneg hs (Real.smoothTransition.nonneg _)
    have : 0 < 1 / (128 * lam0) := by positivity
    linarith
  · rcases le_or_gt (1 + 128 * lam0 * s) 0 with hx | hx
    · rw [Real.smoothTransition.zero_of_nonpos hx, mul_zero]
      have : 0 < 1 / (128 * lam0) := by positivity
      linarith
    · have hle : Real.smoothTransition (1 + 128 * lam0 * s) ≤ 1 :=
        Real.smoothTransition.le_one _
      have hge : s * 1 ≤ s * Real.smoothTransition (1 + 128 * lam0 * s) :=
        mul_le_mul_of_nonpos_left hle hs.le
      have hs' : -(1 / (128 * lam0)) ≤ s := by
        have h128 : 0 < 128 * lam0 := by positivity
        have key : -1 < s * (128 * lam0) := by nlinarith
        rw [show -(1 / (128 * lam0)) = (-1) / (128 * lam0) by ring, div_le_iff₀ h128]
        linarith
      linarith

/-- The denominator of `λ` is at least `1/2`. -/
lemma trkH4w_den_ge {lam0 : ℝ} (hl : 0 < lam0) (s : ℝ) :
    1 / 2 ≤ 1 + 64 * lam0 * (s * Real.smoothTransition (1 + 128 * lam0 * s)) := by
  have h := trkH4w_sST_ge hl s
  have h64 : 0 < 64 * lam0 := by positivity
  have : 64 * lam0 * (-(1 / (128 * lam0))) ≤ 64 * lam0 * (s * Real.smoothTransition (1 + 128 * lam0 * s)) :=
    mul_le_mul_of_nonneg_left h h64.le
  have hc : 64 * lam0 * (-(1 / (128 * lam0))) = -(1 / 2) := by
    field_simp
    ring
  linarith

/-- The denominator of `λ` is positive. -/
lemma trkH4w_den_pos {lam0 : ℝ} (hl : 0 < lam0) (s : ℝ) :
    0 < 1 + 64 * lam0 * (s * Real.smoothTransition (1 + 128 * lam0 * s)) := by
  linarith [trkH4w_den_ge hl s]

/-- `λ` is smooth on `ℝ`. -/
lemma trkH4w_lam_contDiff {lam0 : ℝ} (hl : 0 < lam0) :
    ContDiff ℝ (⊤ : ℕ∞) (VPFPChaos.Tracking.H4.Close.trkH4c_lamExt lam0) := by
  unfold VPFPChaos.Tracking.H4.Close.trkH4c_lamExt
  have hST : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.smoothTransition (1 + 128 * lam0 * s)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hD : ContDiff ℝ (⊤ : ℕ∞)
      (fun s : ℝ => 1 + 64 * lam0 * (s * Real.smoothTransition (1 + 128 * lam0 * s))) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.mul hST))
  exact contDiff_const.div hD (fun s => (trkH4w_den_pos hl s).ne')

/-- For `s ≥ 0`, `λ(s) = lam0 / (1 + 64 lam0 s)`. -/
lemma trkH4w_lam_formula {lam0 : ℝ} (hl : 0 < lam0) {s : ℝ} (hs : 0 ≤ s) :
    VPFPChaos.Tracking.H4.Close.trkH4c_lamExt lam0 s = lam0 / (1 + 64 * lam0 * s) := by
  unfold VPFPChaos.Tracking.H4.Close.trkH4c_lamExt
  have hx : 1 ≤ 1 + 128 * lam0 * s := by
    have : 0 ≤ 128 * lam0 * s := by positivity
    linarith
  rw [Real.smoothTransition.one_of_one_le hx, mul_one]

/-- `λ' = -64 λ²` for `s ≥ 0`. -/
lemma trkH4w_lam_hasDerivAt {lam0 : ℝ} (hl : 0 < lam0) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (VPFPChaos.Tracking.H4.Close.trkH4c_lamExt lam0)
      (-64 * (VPFPChaos.Tracking.H4.Close.trkH4c_lamExt lam0 s) ^ 2) s := by
  have hx : 1 ≤ 1 + 128 * lam0 * s := by
    have : 0 ≤ 128 * lam0 * s := by positivity
    linarith
  -- derivative of `h(s) = s * smoothTransition(1 + 128 lam0 s)`
  have hA : HasDerivAt (fun r : ℝ => 1 + 128 * lam0 * r) (128 * lam0) s := by
    simpa using ((hasDerivAt_id s).const_mul (128 * lam0)).const_add 1
  have hST : HasDerivAt (fun r : ℝ => Real.smoothTransition (1 + 128 * lam0 * r))
      (0 * (128 * lam0)) s := by
    exact (trkH4w_st_hasDerivAt_ge hx).comp s hA
  have hH : HasDerivAt (fun r : ℝ => r * Real.smoothTransition (1 + 128 * lam0 * r))
      (1 * Real.smoothTransition (1 + 128 * lam0 * s) + s * (0 * (128 * lam0))) s :=
    (hasDerivAt_id s).mul hST
  have hD : HasDerivAt (fun r : ℝ => 1 + 64 * lam0 * (r * Real.smoothTransition (1 + 128 * lam0 * r)))
      (64 * lam0 * (1 * Real.smoothTransition (1 + 128 * lam0 * s) + s * (0 * (128 * lam0)))) s :=
    (hH.const_mul (64 * lam0)).const_add 1
  have hq := (hasDerivAt_const s lam0).div hD (trkH4w_den_pos hl s).ne'
  have hval : Real.smoothTransition (1 + 128 * lam0 * s) = 1 :=
    Real.smoothTransition.one_of_one_le hx
  have hden : 1 + 64 * lam0 * (s * Real.smoothTransition (1 + 128 * lam0 * s))
      = 1 + 64 * lam0 * s := by
    rw [hval, mul_one]
  unfold VPFPChaos.Tracking.H4.Close.trkH4c_lamExt
  convert hq using 1
  have hD0 : (1 + 64 * lam0 * s) ≠ 0 := by
    have : 0 < 1 + 64 * lam0 * s := by positivity
    exact this.ne'
  rw [hval, mul_one]
  field_simp
  ring

/-- Lower bound of `λ` on `[0,T]`. -/
lemma trkH4w_lam_ge {lam0 T : ℝ} (hl : 0 < lam0) (hT : 0 < T) {s : ℝ}
    (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    lam0 / (1 + 64 * lam0 * T) ≤ VPFPChaos.Tracking.H4.Close.trkH4c_lamExt lam0 s := by
  rw [trkH4w_lam_formula hl hs0]
  have hpos : 0 < 1 + 64 * lam0 * s := by positivity
  apply div_le_div_of_nonneg_left hl.le hpos
  nlinarith

end VPFPChaos.Tracking.H4.Close
