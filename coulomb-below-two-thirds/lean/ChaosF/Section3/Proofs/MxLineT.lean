module

public import ChaosF.Section3.Proofs.MxG1B
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Part F, Section 3: line test, file T (profiles `mx_r`, `mx_t1`, `mx_t2`, prefix `mx_`)

Radial cutoff `mx_r`, the monotone profile `mx_t1`, and the antitone profile `mx_t2` (normalised
primitive of the bump `mx_bp`), with their smoothness, bounds and derivative support. -/

@[expose] public section
namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Radial cutoff `r`: `1` on `[1/4,4]`, `0` outside `[1/16,16]`. -/
noncomputable def mx_r (s : ℝ) : ℝ := (1 - mx_h (16 * s)) * mx_h (s / 4)

/-- `t1`: `0` on `(-∞,-2]`, `1` on `[-1,∞)`, monotone increasing. -/
noncomputable def mx_t1 (s : ℝ) : ℝ := Real.smoothTransition (s + 2)

/-- Bump profile `mx_bp`: `1` on `[-50,50]`, `0` outside `(-60,60)`, nonnegative. -/
noncomputable def mx_bp (s : ℝ) : ℝ :=
  Real.smoothTransition ((s + 60) / 10) * Real.smoothTransition ((60 - s) / 10)

/-- Normalising constant `∫_{-60}^{60} mx_bp`. -/
noncomputable def mx_Z : ℝ := intervalIntegral (fun y => mx_bp y) (-60) 60 volume

/-- `t2`: `1 - (∫_{-60}^{s} mx_bp)/mx_Z`; `1` on `(-∞,-60]`, `0` on `[60,∞)`, antitone,
with derivative `-mx_bp/mx_Z`. -/
noncomputable def mx_t2 (s : ℝ) : ℝ := 1 - (intervalIntegral (fun y => mx_bp y) (-60) s volume) / mx_Z

lemma mx_t1_contDiff : ContDiff ℝ (⊤ : ℕ∞) mx_t1 :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

lemma mx_bp_contDiff : ContDiff ℝ (⊤ : ℕ∞) mx_bp := by
  unfold mx_bp
  exact (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 10)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 10))

lemma mx_bp_nonneg (s : ℝ) : 0 ≤ mx_bp s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma mx_bp_one {s : ℝ} (h : |s| ≤ 50) : mx_bp s = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold mx_bp
  rw [Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ (s + 60) / 10),
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ (60 - s) / 10), mul_one]

lemma mx_bp_zero {s : ℝ} (h : s ≤ -60 ∨ 60 ≤ s) : mx_bp s = 0 := by
  unfold mx_bp
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : (s + 60) / 10 ≤ 0), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : (60 - s) / 10 ≤ 0), mul_zero]

lemma mx_bp_pos {s : ℝ} (h1 : -60 < s) (h2 : s < 60) : 0 < mx_bp s :=
  mul_pos (Real.smoothTransition.pos_of_pos (by linarith)) (Real.smoothTransition.pos_of_pos (by linarith))

lemma mx_bp_cont : Continuous mx_bp := mx_bp_contDiff.continuous

lemma mx_Z_pos : 0 < mx_Z :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (mx_bp_cont.intervalIntegrable (μ := volume) _ _)
    (fun x hx => mx_bp_pos hx.1 hx.2) (by norm_num)

lemma mx_F_zero {s : ℝ} (hs : s ≤ -60) : intervalIntegral (fun y => mx_bp y) (-60) s volume = 0 := by
  have h : intervalIntegral (fun y => mx_bp y) (-60) s volume = intervalIntegral (fun _ => (0 : ℝ)) (-60) s volume := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_ge hs] at hy
    exact mx_bp_zero (Or.inl hy.2)
  rw [h]
  simp

lemma mx_F_top {s : ℝ} (hs : 60 ≤ s) : intervalIntegral (fun y => mx_bp y) (-60) s volume = mx_Z := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (mx_bp_cont.intervalIntegrable (μ := volume) (-60) 60) (mx_bp_cont.intervalIntegrable (μ := volume) 60 s)
  have h2 : intervalIntegral (fun y => mx_bp y) 60 s volume = 0 := by
    have h : intervalIntegral (fun y => mx_bp y) 60 s volume = intervalIntegral (fun _ => (0 : ℝ)) 60 s volume := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le hs] at hy
      exact mx_bp_zero (Or.inr hy.1)
    rw [h]
    simp
  rw [← h1, h2, add_zero]
  rfl

lemma mx_F_bounds (s : ℝ) :
    0 ≤ intervalIntegral (fun y => mx_bp y) (-60) s volume ∧ intervalIntegral (fun y => mx_bp y) (-60) s volume ≤ mx_Z := by
  rcases le_total s (-60) with hs | hs
  · rw [mx_F_zero hs]
    exact ⟨le_rfl, mx_Z_pos.le⟩
  rcases le_total s 60 with hs' | hs'
  · have hadj := intervalIntegral.integral_add_adjacent_intervals
      (mx_bp_cont.intervalIntegrable (μ := volume) (-60) s) (mx_bp_cont.intervalIntegrable (μ := volume) s 60)
    have hA : 0 ≤ intervalIntegral (fun y => mx_bp y) (-60) s volume :=
      intervalIntegral.integral_nonneg hs (fun u _ => mx_bp_nonneg u)
    have hB : 0 ≤ intervalIntegral (fun y => mx_bp y) s 60 volume :=
      intervalIntegral.integral_nonneg hs' (fun u _ => mx_bp_nonneg u)
    refine ⟨hA, ?_⟩
    unfold mx_Z
    linarith
  · rw [mx_F_top hs']
    exact ⟨mx_Z_pos.le, le_rfl⟩

lemma mx_t2_one {s : ℝ} (hs : s ≤ -60) : mx_t2 s = 1 := by
  unfold mx_t2
  rw [mx_F_zero hs]
  simp

lemma mx_t2_zero {s : ℝ} (hs : 60 ≤ s) : mx_t2 s = 0 := by
  unfold mx_t2
  rw [mx_F_top hs, div_self mx_Z_pos.ne']
  simp

lemma mx_t2_bounds (s : ℝ) : 0 ≤ mx_t2 s ∧ mx_t2 s ≤ 1 := by
  obtain ⟨h1, h2⟩ := mx_F_bounds s
  have hZ := mx_Z_pos
  have hq0 : 0 ≤ (intervalIntegral (fun y => mx_bp y) (-60) s volume) / mx_Z := div_nonneg h1 hZ.le
  have hq1 : (intervalIntegral (fun y => mx_bp y) (-60) s volume) / mx_Z ≤ 1 := (div_le_one hZ).2 h2
  unfold mx_t2
  constructor <;> linarith

lemma mx_t2_hasDerivAt (s : ℝ) : HasDerivAt mx_t2 (-(mx_bp s / mx_Z)) s := by
  have hF : HasDerivAt (fun u => intervalIntegral (fun y => mx_bp y) (-60) u volume) (mx_bp s) s :=
    (mx_bp_cont.integral_hasStrictDerivAt (-60) s).hasDerivAt
  unfold mx_t2
  exact (hF.div_const mx_Z).const_sub 1

lemma mx_t2_deriv (s : ℝ) : deriv mx_t2 s = -(mx_bp s / mx_Z) := (mx_t2_hasDerivAt s).deriv

lemma mx_t2_contDiff : ContDiff ℝ (⊤ : ℕ∞) mx_t2 := by
  refine contDiff_infty_iff_deriv.2 ⟨fun s => (mx_t2_hasDerivAt s).differentiableAt, ?_⟩
  have h : deriv mx_t2 = fun s => -(mx_bp s / mx_Z) := funext mx_t2_deriv
  rw [h]
  exact (mx_bp_contDiff.div_const mx_Z).neg

lemma mx_t2_deriv_compact : HasCompactSupport (deriv mx_t2) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (-60 : ℝ)) (b := 60))
  intro s hs
  have h : s ≤ -60 ∨ 60 ≤ s := by
    by_cases h1 : s ≤ -60
    · exact Or.inl h1
    · right
      by_contra h2
      exact hs ⟨by linarith [not_le.1 h1], by linarith [not_le.1 h2]⟩
  rw [mx_t2_deriv, mx_bp_zero h, zero_div, neg_zero]

lemma mx_r_contDiff : ContDiff ℝ (⊤ : ℕ∞) mx_r := by
  unfold mx_r
  exact (contDiff_const.sub (mx_h_contDiff.comp (contDiff_const.mul contDiff_id))).mul
    (mx_h_contDiff.comp (contDiff_id.div_const 4))

lemma mx_r_zero_of_le {s : ℝ} (hs : s ≤ 1 / 16) : mx_r s = 0 := by
  unfold mx_r
  rw [mx_h_one (by linarith : 16 * s ≤ 1)]
  simp

lemma mx_r_zero_of_ge {s : ℝ} (hs : 16 ≤ s) : mx_r s = 0 := by
  unfold mx_r
  rw [mx_h_zero (by linarith : (4 : ℝ) ≤ s / 4)]
  simp

lemma mx_r_bounds (s : ℝ) : 0 ≤ mx_r s ∧ mx_r s ≤ 1 := by
  unfold mx_r
  have h1 := mx_h_nonneg (16 * s)
  have h2 := mx_h_le_one (16 * s)
  have h3 := mx_h_nonneg (s / 4)
  have h4 := mx_h_le_one (s / 4)
  constructor <;> nlinarith [mul_nonneg h1 h3, mul_nonneg (sub_nonneg.2 h2) h3]

lemma mx_r_deriv_compact : HasCompactSupport (deriv mx_r) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (1 / 16 : ℝ)) (b := 16))
  intro s hs
  have h : s < 1 / 16 ∨ 16 < s := by
    by_cases h1 : s < 1 / 16
    · exact Or.inl h1
    · right
      by_contra h2
      exact hs ⟨not_lt.1 h1, not_lt.1 h2⟩
  have hev : mx_r =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    rcases h with h | h
    · exact (eventually_lt_nhds h).mono (fun t ht => mx_r_zero_of_le ht.le)
    · exact (eventually_gt_nhds h).mono (fun t ht => mx_r_zero_of_ge ht.le)
  rw [hev.deriv_eq]
  simp

lemma mx_t1_zero {t : ℝ} (h : t ≤ -2) : mx_t1 t = 0 := by
  unfold mx_t1
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma mx_t1_one {t : ℝ} (h : -1 ≤ t) : mx_t1 t = 1 := by
  unfold mx_t1
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma mx_t1_bounds (s : ℝ) : 0 ≤ mx_t1 s ∧ mx_t1 s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma mx_t1_deriv_zero {s : ℝ} (hs : s < -2 ∨ -1 < s) : deriv mx_t1 s = 0 := by
  rcases hs with h | h
  · have hev : mx_t1 =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds h).mono (fun t ht => mx_t1_zero ht.le)
    rw [hev.deriv_eq]
    simp
  · have hev : mx_t1 =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
      (eventually_gt_nhds h).mono (fun t ht => mx_t1_one ht.le)
    rw [hev.deriv_eq]
    simp

lemma mx_t1_deriv_compact : HasCompactSupport (deriv mx_t1) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := -1))
  intro s hs
  have h : s < -2 ∨ -1 < s := by
    by_cases h1 : s < -2
    · exact Or.inl h1
    · right
      by_contra h2
      exact hs ⟨not_lt.1 h1, not_lt.1 h2⟩
  exact mx_t1_deriv_zero h

end ChaosF.Proofs
