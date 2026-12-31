module

public import CoulombCutoff.Long.S1Intro.DataCriterion
public import CoulombCutoff.Long.S1Intro.DataExamples
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The bump density is a long datum (rev3 `eq:data`)

The normalised bump `c₀ exp(-1/(1-|z|²))` on `|z| < 1`, zero outside, on `ℝ⁶ = Pos × Pos`
(`|z|` the Euclidean norm, `|z|² = |z_x|² + |z_v|²`), is an admissible datum `IsLongDatum W n fin`
(`bump_isLongDatum`), by the sufficient condition `isLongDatum_of_decay_holder` with `n = 4`,
`d₀ = 1/2`. The function is `c₀ · expNegInvGlue (1 - |z|²)`, which is smooth with compact support;
for `s > 0`, `(c₀ E)^s = c₀^s · expNegInvGlue ((1 - |z|²)/s)` is again smooth with compact support,
so the Hölder hypotheses of the criterion follow from `ext_holder_of_smooth`.

Helpers carry the prefix `ext_`. Main declaration: `bump_isLongDatum`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The squared Euclidean norm `|z|² = |z_x|² + |z_v|²` on `ℝ⁶ = Pos × Pos`. -/
noncomputable def ext_normSq (z : Phase) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

lemma ext_normSq_contDiff : ContDiff ℝ 2 ext_normSq := by
  unfold ext_normSq
  exact ((contDiff_norm_sq ℝ (n := 2)).comp contDiff_fst).add
    ((contDiff_norm_sq ℝ (n := 2)).comp contDiff_snd)

lemma ext_normSq_nonneg (z : Phase) : 0 ≤ ext_normSq z := by
  unfold ext_normSq; positivity

/-- The unnormalised bump `exp(-1/(1-|z|²))` for `|z| < 1`, zero otherwise. -/
noncomputable def ext_bumpE (z : Phase) : ℝ := expNegInvGlue (1 - ext_normSq z)

lemma ext_bumpE_contDiff : ContDiff ℝ 2 ext_bumpE :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub ext_normSq_contDiff)

lemma ext_bumpE_nonneg (z : Phase) : 0 ≤ ext_bumpE z := expNegInvGlue.nonneg _

/-- Outside the closed unit ball (sup norm on `Pos × Pos`) the bump vanishes. -/
lemma ext_bumpE_eq_zero_of_not_mem {z : Phase} (hz : z ∉ Metric.closedBall (0 : Phase) 1) :
    ext_bumpE z = 0 := by
  have h1 : 1 < ‖z‖ := by
    rw [mem_closedBall_zero_iff, not_le] at hz; exact hz
  rw [Prod.norm_def, lt_max_iff] at h1
  unfold ext_bumpE
  apply expNegInvGlue.zero_of_nonpos
  unfold ext_normSq
  rcases h1 with h | h
  · nlinarith [sq_nonneg ‖z.2‖, norm_nonneg z.1, norm_nonneg z.2]
  · nlinarith [sq_nonneg ‖z.1‖, norm_nonneg z.1, norm_nonneg z.2]

lemma ext_hasCompactSupport_of_zero {h : Phase → ℝ}
    (h0 : ∀ z, z ∉ Metric.closedBall (0 : Phase) 1 → h z = 0) : HasCompactSupport h :=
  HasCompactSupport.intro (isCompact_closedBall _ _) (fun z hz => h0 z hz)

lemma ext_bumpE_hasCompactSupport : HasCompactSupport ext_bumpE :=
  ext_hasCompactSupport_of_zero fun _ hz => ext_bumpE_eq_zero_of_not_mem hz

/-- Smooth compactly supported maps are `C¹` with bounded values and derivative, and their
derivative is `α`-Hölder for `0 < α ≤ 1`. -/
lemma ext_holder_of_smooth {h : Phase → ℝ} (hC : ContDiff ℝ 2 h) (hcs : HasCompactSupport h)
    {α : NNReal} (hα0 : 0 < α) (hα1 : (α : ℝ) ≤ 1) :
    ContDiff ℝ 1 h ∧ (∃ C : ℝ, ∀ z, |h z| ≤ C ∧ ‖fderiv ℝ h z‖ ≤ C) ∧
      ∃ C : NNReal, HolderWith C α (fderiv ℝ h) := by
  have hc1 : ContDiff ℝ 1 h := hC.of_le (by norm_num)
  have hfd : ContDiff ℝ 1 (fderiv ℝ h) := hC.fderiv_right (m := 1) (by norm_num)
  obtain ⟨Mh, hMh⟩ := hC.continuous.bounded_above_of_compact_support hcs
  obtain ⟨Mf, hMf⟩ := hfd.continuous.bounded_above_of_compact_support (hcs.fderiv ℝ)
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hcs.fderiv ℝ) hfd one_ne_zero
  set C0 : ℝ := max (max Mh 0) (max Mf 0) with hC0
  have hhb : ∀ z, |h z| ≤ C0 := fun z => by
    have := hMh z
    rw [Real.norm_eq_abs] at this
    exact this.trans ((le_max_left Mh 0).trans (le_max_left _ _))
  have hfb : ∀ z, ‖fderiv ℝ h z‖ ≤ C0 := fun z =>
    (hMf z).trans ((le_max_left Mf 0).trans (le_max_right _ _))
  have hC0nn : 0 ≤ C0 := le_max_of_le_left (le_max_right Mh 0)
  refine ⟨hc1, ⟨C0, fun z => ⟨hhb z, hfb z⟩⟩, ?_⟩
  obtain ⟨C, hC'⟩ := holderWith_of_lip_bdd (f := fderiv ℝ h) (K := (K : ℝ))
    (M := C0) K.2 hC0nn
    (fun x y => by simpa using hK.dist_le_mul x y)
    hfb hα0 hα1
  exact ⟨C, hC'⟩
lemma ext_one_le_normSq {z : Phase} (hz : z ∉ Metric.closedBall (0 : Phase) 1) :
    1 ≤ ext_normSq z := by
  have h1 : 1 < ‖z‖ := by
    rw [mem_closedBall_zero_iff, not_le] at hz; exact hz
  rw [Prod.norm_def, lt_max_iff] at h1
  unfold ext_normSq
  rcases h1 with h | h
  · nlinarith [sq_nonneg ‖z.2‖, norm_nonneg z.1, norm_nonneg z.2]
  · nlinarith [sq_nonneg ‖z.1‖, norm_nonneg z.1, norm_nonneg z.2]

/-- The normalising constant `∫ exp(-1/(1-|z|²))`. -/
noncomputable def ext_mass : ℝ := ∫ z, ext_bumpE z

lemma ext_bumpE_zero_pos : 0 < ext_bumpE 0 := by
  have h0 : ext_normSq 0 = 0 := by simp [ext_normSq]
  unfold ext_bumpE
  rw [h0, sub_zero]
  exact expNegInvGlue.pos_of_pos one_pos

lemma ext_mass_pos : 0 < ext_mass := by
  exact ext_bumpE_contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := 0) ext_bumpE_hasCompactSupport (fun z => ext_bumpE_nonneg z) ext_bumpE_zero_pos.ne'

/-- The power identity `(c E)^s = c^s · expNegInvGlue((1-|z|²)/s)` for `s > 0`. -/
lemma ext_rpow_bumpE {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (z : Phase) :
    (c * ext_bumpE z) ^ s = c ^ s * expNegInvGlue ((1 - ext_normSq z) / s) := by
  unfold ext_bumpE
  by_cases hx : 1 - ext_normSq z ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hx, mul_zero, Real.zero_rpow hs.ne',
      expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx hs.le), mul_zero]
  · push_neg at hx
    have hE : expNegInvGlue (1 - ext_normSq z) = Real.exp (-(1 - ext_normSq z)⁻¹) := by
      rw [expNegInvGlue, if_neg (not_le.2 hx)]
    have hE2 : expNegInvGlue ((1 - ext_normSq z) / s) =
        Real.exp (-((1 - ext_normSq z) / s)⁻¹) := by
      rw [expNegInvGlue, if_neg (not_le.2 (div_pos hx hs))]
    rw [hE, hE2, Real.mul_rpow hc (Real.exp_pos _).le, ← Real.exp_mul]
    rw [show -(1 - ext_normSq z)⁻¹ * s = -((1 - ext_normSq z) / s)⁻¹ by rw [inv_div]; ring]

/-- `(c E)^s` is smooth with compact support for `s > 0`. -/
lemma ext_pow_smooth {s : ℝ} (hs : 0 < s) (c : ℝ) (hc : 0 ≤ c) :
    ContDiff ℝ 2 (fun z => (c * ext_bumpE z) ^ s) ∧
      HasCompactSupport (fun z => (c * ext_bumpE z) ^ s) := by
  have hfun : (fun z => (c * ext_bumpE z) ^ s) =
      fun z => c ^ s * expNegInvGlue ((1 - ext_normSq z) / s) :=
    funext (ext_rpow_bumpE hs hc)
  rw [hfun]
  refine ⟨contDiff_const.mul (expNegInvGlue.contDiff.comp
    ((contDiff_const.sub ext_normSq_contDiff).div_const s)), ?_⟩
  refine ext_hasCompactSupport_of_zero (fun z hz => ?_)
  have hle : 1 - ext_normSq z ≤ 0 := by
    have := ext_one_le_normSq hz; linarith
  simp only [expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hle hs.le), mul_zero]

lemma ext_pow_holder {s : ℝ} (hs : 0 < s) (c : ℝ) (hc : 0 ≤ c) {α : NNReal} (hα0 : 0 < α)
    (hα1 : (α : ℝ) ≤ 1) :
    ContDiff ℝ 1 (fun z => (c * ext_bumpE z) ^ s) ∧
      (∃ C : ℝ, ∀ z, |(c * ext_bumpE z) ^ s| ≤ C ∧
        ‖fderiv ℝ (fun z => (c * ext_bumpE z) ^ s) z‖ ≤ C) ∧
      ∃ C : NNReal, HolderWith C α (fderiv ℝ (fun z => (c * ext_bumpE z) ^ s)) := by
  obtain ⟨h1, h2⟩ := ext_pow_smooth hs c hc
  exact ext_holder_of_smooth h1 h2 hα0 hα1

/-- `E ≤ 1`. -/
lemma ext_bumpE_le_one (z : Phase) : ext_bumpE z ≤ 1 := by
  unfold ext_bumpE
  by_cases hx : 1 - ext_normSq z ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos hx]; norm_num
  · push_neg at hx
    have hE : expNegInvGlue (1 - ext_normSq z) = Real.exp (-(1 - ext_normSq z)⁻¹) := by
      rw [expNegInvGlue, if_neg (not_le.2 hx)]
    rw [hE]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 hx.le))

/-- The decay bound `c E(z) ≤ 4c ⟨v⟩^{-4}` (with `⟨v⟩ = (1+|v|²)^{1/2}`). -/
lemma ext_decay (c : ℝ) (hc : 0 ≤ c) :
    ∃ C : ℝ, ∀ z : Phase, c * ext_bumpE z ≤ C * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-(4 : ℝ)) := by
  refine ⟨4 * c, fun z => ?_⟩
  have hpow : 0 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-(4 : ℝ)) :=
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  by_cases hx : 1 - ext_normSq z ≤ 0
  · have h0 : ext_bumpE z = 0 := by unfold ext_bumpE; exact expNegInvGlue.zero_of_nonpos hx
    rw [h0, mul_zero]
    exact mul_nonneg (by linarith) hpow
  · push_neg at hx
    have hv : ‖z.2‖ ^ 2 ≤ 1 := by
      unfold ext_normSq at hx; linarith [sq_nonneg ‖z.1‖]
    have ha : 0 ≤ 1 + ‖z.2‖ ^ 2 := by positivity
    have hpow4 : Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-(4 : ℝ)) = ((1 + ‖z.2‖ ^ 2) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (Real.sqrt_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt ha]
    have hge : (1 : ℝ) / 4 ≤ Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-(4 : ℝ)) := by
      rw [hpow4, show (1 : ℝ) / 4 = (4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by positivity) (by nlinarith)
    have hE := ext_bumpE_le_one z
    have hc4 : c * ext_bumpE z ≤ c := by nlinarith [ext_bumpE_nonneg z]
    nlinarith

/-- The normalised bump density `c₀ exp(-1/(1-|z|²))`, `c₀ = (∫ exp(-1/(1-|z|²)))⁻¹`. -/
noncomputable def bumpDensity (z : Phase) : ℝ := ext_mass⁻¹ * ext_bumpE z

lemma bumpDensity_integral : ∫ z, bumpDensity z = 1 := by
  unfold bumpDensity
  rw [integral_const_mul]
  exact inv_mul_cancel₀ ext_mass_pos.ne'

/-- **The bump is an admissible datum** (rev3 `eq:data`): the normalised density
`c₀ exp(-1/(1-|z|²))` on `|z| < 1`, zero outside, satisfies `IsLongDatum W n` for some
reference density `W` and some `n > 3`. -/
theorem bump_isLongDatum : ∃ (W : Phase → ℝ) (n : ℝ), IsLongDatum W n bumpDensity := by
  have hc : 0 ≤ ext_mass⁻¹ := (inv_pos.2 ext_mass_pos).le
  have hnn : ∀ z, 0 ≤ bumpDensity z := fun z => mul_nonneg hc (ext_bumpE_nonneg z)
  have hcont : Continuous bumpDensity := continuous_const.mul ext_bumpE_contDiff.continuous
  have hcs : HasCompactSupport bumpDensity :=
    ext_hasCompactSupport_of_zero (fun z hz => by
      unfold bumpDensity; rw [ext_bumpE_eq_zero_of_not_mem hz, mul_zero])
  have hint : Integrable bumpDensity := hcont.integrable_of_hasCompactSupport hcs
  have hdecay : ∃ C : ℝ, ∀ z, bumpDensity z ≤ C * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-(4 : ℝ)) :=
    ext_decay ext_mass⁻¹ hc
  have hL1 : Integrable (fun z => bumpDensity z ^ (1 - 1 / 2 : ℝ)) := by
    obtain ⟨h1, h2⟩ := ext_pow_smooth (s := 1 - 1 / 2) (by norm_num) ext_mass⁻¹ hc
    exact h1.continuous.integrable_of_hasCompactSupport h2
  have hholder : ∀ s : ℝ, 0 < s → s < 1 → ∀ α : NNReal, 0 < α → (α : ℝ) < 1 →
      ContDiff ℝ 1 (fun z => bumpDensity z ^ s) ∧
      (∃ C : ℝ, ∀ z, |bumpDensity z ^ s| ≤ C ∧
        ‖fderiv ℝ (fun z => bumpDensity z ^ s) z‖ ≤ C) ∧
      ∃ C : NNReal, HolderWith C α (fderiv ℝ (fun z => bumpDensity z ^ s)) :=
    fun s hs0 _ α hα0 hα1 => ext_pow_holder hs0 ext_mass⁻¹ hc hα0 hα1.le
  obtain ⟨_, _, _, W, hW⟩ := isLongDatum_of_decay_holder (n := 4) (d₀ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) hnn hint bumpDensity_integral hdecay hL1 hholder
  exact ⟨W, _, hW⟩

end CoulombCutoff
