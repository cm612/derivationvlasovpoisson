module

public import RepulsiveChaos.Stress.Setting
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Monoid
public import RepulsiveChaos.Long.TentBounds

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Real InnerProductSpace
open Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem core_identity (a b : E) (ga gb : ℝ) :
    inner ℝ (ga • a - gb • b) (a - b) =
      (ga + gb) / 2 * ‖a - b‖ ^ 2 + (ga - gb) / 2 * (‖a‖ ^ 2 - ‖b‖ ^ 2) := by
  rw [norm_sub_sq_real]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_comm a b, RCLike.conj_to_real]
  ring

theorem conc_bound (s M P Q : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hQ : 0 < Q) (hQP : Q ≤ P)
    (hPM : P ≤ M) :
    (1 - s) * M ^ (-s) * (P - Q) ≤ P ^ (1 - s) - Q ^ (1 - s) := by
  rcases eq_or_lt_of_le hQP with h | h
  · subst h; simp
  have hcont : ContinuousOn (fun x : ℝ => x ^ (1 - s)) (Set.Icc Q P) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x (1 - s) (Or.inl (by linarith [hx.1]))).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo Q P, HasDerivAt (fun x : ℝ => x ^ (1 - s))
      ((1 - s) * x ^ (-s)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have := Real.hasDerivAt_rpow_const (x := x) (p := 1 - s) (Or.inl hx0)
    have e : 1 - s - 1 = -s := by ring
    rw [e] at this
    exact this
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (1 - s))
    (fun x : ℝ => (1 - s) * x ^ (-s)) h hcont hderiv
  have hξpos : 0 < ξ := by linarith [hξ.1]
  have hξP : ξ ≤ M := by linarith [hξ.2]
  have hmono : M ^ (-s) ≤ ξ ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos hξpos hξP (by linarith)
  have hslope : (P ^ (1 - s) - Q ^ (1 - s)) = (1 - s) * ξ ^ (-s) * (P - Q) := by
    have hne : P - Q ≠ 0 := by linarith
    field_simp at hξeq
    linarith [hξeq]
  rw [hslope]
  have h1s : 0 ≤ 1 - s := by linarith
  have hPQ : 0 ≤ P - Q := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hmono (mul_nonneg h1s hPQ)]

theorem rpow_one_sub (s P : ℝ) (hP : 0 < P) : P ^ (1 - s) = P * P ^ (-s) := by
  rw [show 1 - s = 1 + -s by ring, Real.rpow_add hP, Real.rpow_one]

/-- strong monotonicity of `z ↦ |z|^(-s) z` when `‖b‖ ≤ ‖a‖ ≤ M`. -/
theorem strong_mono_aux (s M : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hM : 0 < M) (a b : E)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ ‖a‖) :
    (1 - s) * M ^ (-s) * ‖a - b‖ ^ 2 ≤
      inner ℝ (‖a‖ ^ (-s) • a - ‖b‖ ^ (-s) • b) (a - b) := by
  rcases eq_or_lt_of_le (norm_nonneg b) with hb0 | hbpos
  · have hb' : b = 0 := norm_eq_zero.1 hb0.symm
    subst hb'
    rw [norm_zero, Real.zero_rpow (by linarith : -s ≠ 0), zero_smul, sub_zero, sub_zero,
      inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
    rcases eq_or_lt_of_le (norm_nonneg a) with ha0 | hapos
    · rw [← ha0]; simp
    · have hmono : M ^ (-s) ≤ ‖a‖ ^ (-s) := Real.rpow_le_rpow_of_nonpos hapos ha (by linarith)
      have hc : (1 - s) * M ^ (-s) ≤ ‖a‖ ^ (-s) := by
        have : 0 ≤ M ^ (-s) := Real.rpow_nonneg hM.le _
        nlinarith
      have hab : ‖a‖ ^ 2 = ‖a‖ ^ 2 := rfl
      nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg ‖a‖)]
  · have hD : ‖a‖ - ‖b‖ ≤ ‖a - b‖ := norm_sub_norm_le a b
    rw [core_identity]
    have hP : 0 < ‖a‖ := lt_of_lt_of_le hbpos hb
    have hga : M ^ (-s) ≤ ‖a‖ ^ (-s) := Real.rpow_le_rpow_of_nonpos hP ha (by linarith)
    have hgb : M ^ (-s) ≤ ‖b‖ ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hbpos (le_trans hb ha) (by linarith)
    have hconc := conc_bound s M ‖a‖ ‖b‖ hs0 hs1 hbpos hb ha
    rw [rpow_one_sub s _ hP, rpow_one_sub s _ hbpos] at hconc
    set ga := ‖a‖ ^ (-s) with hgadef
    set gb := ‖b‖ ^ (-s) with hgbdef
    set c0 := (1 - s) * M ^ (-s) with hc0
    set P := ‖a‖ with hPdef
    set Q := ‖b‖ with hQdef
    set D := ‖a - b‖ with hDdef
    have hc0nn : 0 ≤ c0 := mul_nonneg (by linarith) (Real.rpow_nonneg hM.le _)
    have hc0le : c0 ≤ M ^ (-s) := by
      have : 0 ≤ M ^ (-s) := Real.rpow_nonneg hM.le _
      rw [hc0]; nlinarith
    have h1 : 0 ≤ (ga + gb) / 2 - c0 := by linarith
    have h2 : (P - Q) ^ 2 ≤ D ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hD) (show 0 ≤ D + (P - Q) by linarith)]
    have h3 : c0 * (P - Q) ^ 2 ≤ (ga + gb) / 2 * (P - Q) ^ 2 + (ga - gb) / 2 * (P ^ 2 - Q ^ 2) := by
      have e : (ga + gb) / 2 * (P - Q) ^ 2 + (ga - gb) / 2 * (P ^ 2 - Q ^ 2)
          = (P - Q) * (P * ga - Q * gb) := by ring
      rw [e]
      have hPQ : 0 ≤ P - Q := by linarith
      have : c0 * (P - Q) ≤ P * ga - Q * gb := by rw [hc0]; linarith
      nlinarith [mul_le_mul_of_nonneg_left this hPQ]
    nlinarith [mul_le_mul_of_nonneg_left h2 h1]

theorem strong_mono (s M : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hM : 0 < M) (a b : E)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    (1 - s) * M ^ (-s) * ‖a - b‖ ^ 2 ≤
      inner ℝ (‖a‖ ^ (-s) • a - ‖b‖ ^ (-s) • b) (a - b) := by
  rcases le_total ‖b‖ ‖a‖ with h | h
  · exact strong_mono_aux s M hs0 hs1 hM a b ha h
  · have key := strong_mono_aux s M hs0 hs1 hM b a hb h
    rw [norm_sub_rev] at key
    have e1 : ‖b‖ ^ (-s) • b - ‖a‖ ^ (-s) • a = -(‖a‖ ^ (-s) • a - ‖b‖ ^ (-s) • b) := by abel
    have e2 : b - a = -(a - b) := by abel
    rw [e1, e2, inner_neg_left, inner_neg_right, neg_neg] at key
    exact key


/-! force representation -/

/-- The dimensionless radial coefficient `g(r)/r` of the profile family. -/
noncomputable def radHh (ν : ℕ) (s r : ℝ) : ℝ := ProfileFamily.g ν s r / r

noncomputable def radF (ν : ℕ) (s : ℝ) (z : E) : E := radHh ν s ‖z‖ • z

theorem radHh_of_le (ν : ℕ) (s r : ℝ) (hs : 0 < s) (hs1 : s < 1) (hr0 : 0 < r) (hr1 : r ≤ 3/4) :
    radHh ν s r = r ^ (-s) := by
  unfold radHh
  rw [(ProfileFamily.spec ν s hs hs1).inner r hr0 hr1, rpow_one_sub_div s r hr0]

theorem radHh_of_one_le (ν : ℕ) (s r : ℝ) (hs : 0 < s) (hs1 : s < 1) (hr1 : 1 ≤ r) :
    radHh ν s r = r ^ (-3:ℝ) := by
  unfold radHh
  rw [(ProfileFamily.spec ν s hs hs1).outer r hr1, rpow_neg_two_div r (by linarith)]

/-- `(lam * g r) • (r⁻¹ • z) = lam • radF ν s z` with `r = ‖z‖`. -/
theorem force_identity (ν : ℕ) (s lam : ℝ) (z : E) :
    (lam * ProfileFamily.g ν s ‖z‖) • (‖z‖⁻¹ • z) = lam • radF ν s z := by
  unfold radF radHh
  rw [smul_smul, smul_smul]
  congr 1
  rw [div_eq_mul_inv]
  ring

theorem radHh_nonneg (ν : ℕ) (s r : ℝ) (hr : 0 ≤ r) : 0 ≤ radHh ν s r :=
  div_nonneg (ProfileFamily.nonneg ν s r hr) hr

theorem radF_sub_norm (ν : ℕ) (s : ℝ) (x y : E) :
    ‖radF ν s x - radF ν s y‖ ≤ |radHh ν s ‖x‖| * ‖x - y‖ + |radHh ν s ‖x‖ - radHh ν s ‖y‖| * ‖y‖ := by
  have e : radF ν s x - radF ν s y =
      radHh ν s ‖x‖ • (x - y) + (radHh ν s ‖x‖ - radHh ν s ‖y‖) • y := by
    unfold radF
    simp only [smul_sub, sub_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

theorem radF_eq_g (ν : ℕ) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (z : E) (hz : ‖z‖ ≤ 3/4) :
    radF ν s z = ‖z‖ ^ (-s) • z := by
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
  · have : z = 0 := norm_eq_zero.1 h0.symm
    subst this
    simp [radF, radHh]
  · unfold radF
    rw [radHh_of_le ν s ‖z‖ hs hs1 hpos hz]


theorem rpow_neg3_compare (u : ℝ) (hu : 1 ≤ u) :
    u ^ (-3:ℝ) ≤ 27 * (1 + 2 * u) ^ (-3:ℝ) := by
  have h1 : (3 * u) ^ (-3:ℝ) ≤ (1 + 2 * u) ^ (-3:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have h2 : (3 * u) ^ (-3:ℝ) = (3:ℝ) ^ (-3:ℝ) * u ^ (-3:ℝ) :=
    Real.mul_rpow (by norm_num) (by linarith)
  have h3 : (3:ℝ) ^ (-3:ℝ) = 1 / 27 := by
    rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, rpow_neg_natish 3 (by norm_num)]
    norm_num
  rw [h2, h3] at h1
  linarith

theorem rpow_neg3_five : (5:ℝ) ^ (-3:ℝ) = 1 / 125 := by
  rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, rpow_neg_natish 5 (by norm_num)]
  norm_num

theorem radF_lip_ann (ν : ℕ) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (x y : Pos) (hx1 : 1/4 ≤ ‖x‖)
    (hx2 : ‖x‖ ≤ 5) (hy1 : 1/4 ≤ ‖y‖) (hy2 : ‖y‖ ≤ 5) :
    ‖radF ν s x - radF ν s y‖ ≤ ProfileFamily.Cg * ‖x - y‖ :=
  (ProfileFamily.spec ν s hs hs1).lip_ann x y hx1 hx2 hy1 hy2

theorem radF_far (ν : ℕ) (s m : ℝ) (hs : 0 < s) (hs1 : s < 1) (hm1 : 1 ≤ m) (x y : Pos)
    (hmx : m ≤ ‖x‖) (hmy : m ≤ ‖y‖) (hd : ‖x - y‖ ≤ 1/2) :
    ‖radF ν s x - radF ν s y‖ ≤ ProfileFamily.Cg * m ^ (-3:ℝ) * ‖x - y‖ :=
  (ProfileFamily.spec ν s hs hs1).lip_far m hm1 x y hmx hmy hd

/-- The pairwise term `⟨n, F(z) - F(z - X)⟩` with `n = X/‖X‖`. -/
noncomputable def radT (ν : ℕ) (s : ℝ) (X z : E) : ℝ :=
  inner ℝ (‖X‖⁻¹ • X) (radF ν s z - radF ν s (z - X))

theorem radT_near (ν : ℕ) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (X z : E) (hX : 0 < ‖X‖)
    (hXr : ‖X‖ ≤ 1/4) (hz : ‖z‖ ≤ ‖X‖) :
    (1 - s) * 2 ^ (-s) * ‖X‖ ^ (1 - s) ≤ radT ν s X z := by
  unfold radT
  have hz1 : ‖z‖ ≤ 3/4 := by linarith
  have hw : ‖z - X‖ ≤ 2 * ‖X‖ := by have := norm_sub_le z X; linarith
  have hw1 : ‖z - X‖ ≤ 3/4 := by linarith
  rw [radF_eq_g ν s hs hs1 z hz1, radF_eq_g ν s hs hs1 (z - X) hw1]
  have sm := strong_mono s (2 * ‖X‖) hs hs1 (by linarith) z (z - X) (by linarith) hw
  rw [sub_sub_cancel] at sm
  set v := ‖z‖ ^ (-s) • z - ‖z - X‖ ^ (-s) • (z - X) with hv
  rw [real_inner_smul_left, ← real_inner_comm X v]
  have hfin : (1 - s) * 2 ^ (-s) * ‖X‖ ^ (1 - s)
      = ‖X‖⁻¹ * ((1 - s) * (2 * ‖X‖) ^ (-s) * ‖X‖ ^ 2) := by
    rw [Real.mul_rpow (by norm_num) hX.le, rpow_one_sub s _ hX]
    field_simp
  rw [hfin]
  exact mul_le_mul_of_nonneg_left sm (inv_nonneg.2 hX.le)

theorem radT_mid (ν : ℕ) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (X z : E) (hX : 0 < ‖X‖)
    (hXr : ‖X‖ ≤ 1/4) (hz1 : ‖X‖ < ‖z‖) (hz2 : ‖z‖ ≤ 1/2) :
    0 ≤ radT ν s X z := by
  unfold radT
  have hz1' : ‖z‖ ≤ 3/4 := by linarith
  have hw : ‖z - X‖ ≤ 3 / 4 := by have := norm_sub_le z X; linarith
  have hw1 : ‖z - X‖ ≤ 3/4 := by linarith
  rw [radF_eq_g ν s hs hs1 z hz1', radF_eq_g ν s hs hs1 (z - X) hw1]
  have sm := strong_mono s (3 / 4) hs hs1 (by norm_num) z (z - X) (by linarith) hw
  rw [sub_sub_cancel] at sm
  set v := ‖z‖ ^ (-s) • z - ‖z - X‖ ^ (-s) • (z - X) with hv
  rw [real_inner_smul_left, ← real_inner_comm X v]
  have hnn : 0 ≤ (1 - s) * (3 / 4 : ℝ) ^ (-s) * ‖X‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)) (sq_nonneg _)
  exact mul_nonneg (inv_nonneg.2 hX.le) (le_trans hnn sm)

theorem radT_far (ν : ℕ) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (X z : Pos) (hX : 0 < ‖X‖)
    (hXr : ‖X‖ ≤ 1/4) (hz : 1/2 < ‖z‖) :
    -(600000 * ProfileFamily.Cg * ‖X‖ * (1 + ‖z‖) ^ (-3:ℝ)) ≤ radT ν s X z := by
  unfold radT
  have hn : ‖‖X‖⁻¹ • X‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hX), inv_mul_cancel₀ hX.ne']
  have hcs := abs_real_inner_le_norm (‖X‖⁻¹ • X) (radF ν s z - radF ν s (z - X))
  rw [hn, one_mul] at hcs
  have hsub : z - (z - X) = X := sub_sub_cancel z X
  have hpos : 0 ≤ (1 + ‖z‖) ^ (-3:ℝ) := Real.rpow_nonneg (by positivity) _
  have hCg0 : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  have hKnn : 0 ≤ 600000 * ProfileFamily.Cg * ‖X‖ * (1 + ‖z‖) ^ (-3:ℝ) := by positivity
  have hv : ‖radF ν s z - radF ν s (z - X)‖ ≤ 600000 * ProfileFamily.Cg * ‖X‖ * (1 + ‖z‖) ^ (-3:ℝ) := by
    rcases le_total ‖z‖ 4 with h4 | h4
    · have hA := radF_lip_ann ν s hs hs1 z (z - X) (by linarith) (by linarith)
        (by have := norm_sub_norm_le z X; linarith) (by have := norm_sub_le z X; linarith)
      rw [hsub] at hA
      have h5 : (5:ℝ) ^ (-3:ℝ) ≤ (1 + ‖z‖) ^ (-3:ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      rw [rpow_neg3_five] at h5
      nlinarith [norm_nonneg X, mul_nonneg hCg0.le (norm_nonneg X), mul_le_mul_of_nonneg_left h5 (mul_nonneg hCg0.le (norm_nonneg X))]
    · have hm1 : (1:ℝ) ≤ ‖z‖ / 2 := by linarith
      have hB := radF_far ν s (‖z‖ / 2) hs hs1 hm1 z (z - X) (by linarith)
        (by have := norm_sub_norm_le z X; linarith) (by rw [hsub]; linarith)
      rw [hsub] at hB
      have hc := rpow_neg3_compare (‖z‖ / 2) hm1
      have e2 : 1 + 2 * (‖z‖ / 2) = 1 + ‖z‖ := by ring
      rw [e2] at hc
      have hXnn := norm_nonneg X
      nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg hCg0.le hXnn), mul_nonneg hCg0.le hXnn]
  linarith [neg_abs_le (inner ℝ (‖X‖⁻¹ • X) (radF ν s z - radF ν s (z - X))), abs_le.1 hcs]

theorem radT_lower (ν : ℕ) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (X z : Pos) (hX : 0 < ‖X‖)
    (hXr : ‖X‖ ≤ 1/4) :
    (1 - s) * 2 ^ (-s) * ‖X‖ ^ (1 - s) * (if ‖z‖ ≤ ‖X‖ then 1 else 0)
      - 600000 * ProfileFamily.Cg * ‖X‖ * (1 + ‖z‖) ^ (-3:ℝ) * (if z = 0 then 0 else 1)
      ≤ radT ν s X z := by
  by_cases hzX : ‖z‖ ≤ ‖X‖
  · rw [if_pos hzX, mul_one]
    have hnear := radT_near ν s hs hs1 X z hX hXr hzX
    have hCg0 : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
    have hnn : 0 ≤ 600000 * ProfileFamily.Cg * ‖X‖ * (1 + ‖z‖) ^ (-3:ℝ) * (if z = 0 then 0 else 1) := by
      apply mul_nonneg (by positivity)
      split_ifs <;> norm_num
    linarith
  · rw [if_neg hzX]
    have hz0 : z ≠ 0 := fun h => hzX (by rw [h, norm_zero]; exact hX.le)
    rw [if_neg hz0]
    have hCg0 : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
    have hKnn : 0 ≤ 600000 * ProfileFamily.Cg * ‖X‖ * (1 + ‖z‖) ^ (-3:ℝ) := by positivity
    by_cases h2 : ‖z‖ ≤ 1/2
    · have hmid := radT_mid ν s hs hs1 X z hX hXr (lt_of_not_ge hzX) h2
      simp only [mul_zero, zero_sub, mul_one]
      linarith
    · have hfar := radT_far ν s hs hs1 X z hX hXr (lt_of_not_ge h2)
      simp only [mul_zero, zero_sub, mul_one]
      linarith


/-- first derivative of the norm of a differentiable curve away from `0` -/
theorem norm_curve_hasDerivAt {X : ℝ → E} {V : E} {t : ℝ} (hX : HasDerivAt X V t)
    (hXt : X t ≠ 0) :
    HasDerivAt (fun t => ‖X t‖) (inner ℝ (X t) V / ‖X t‖) t := by
  have hne : inner ℝ (X t) (X t) ≠ 0 := inner_self_ne_zero.2 hXt
  have h1 : HasDerivAt (fun t => inner ℝ (X t) (X t)) (inner ℝ (X t) V + inner ℝ V (X t)) t :=
    hX.inner ℝ hX
  have h2 := h1.sqrt hne
  have hfun : (fun t => ‖X t‖) = fun t => √(inner ℝ (X t) (X t)) := by
    funext s
    exact norm_eq_sqrt_real_inner (X s)
  rw [hfun]
  convert h2 using 1
  have hn : ‖X t‖ ≠ 0 := norm_ne_zero_iff.2 hXt
  rw [← norm_eq_sqrt_real_inner, real_inner_comm (X t) V]
  field_simp
  ring


theorem curve_second_ge {X V A : ℝ → E} {t0 : ℝ}
    (hX : ∀ᶠ t in nhds t0, HasDerivAt X (V t) t) (hV : ∀ᶠ t in nhds t0, HasDerivAt V (A t) t)
    (hX0 : X t0 ≠ 0) :
    (∀ᶠ t in nhds t0, HasDerivAt (fun t => ‖X t‖) (inner ℝ (X t) (V t) / ‖X t‖) t) ∧
    ∃ K : ℝ, HasDerivAt (fun t => inner ℝ (X t) (V t) / ‖X t‖) K t0 ∧
      inner ℝ (‖X t0‖⁻¹ • X t0) (A t0) ≤ K := by
  have hXt0 : HasDerivAt X (V t0) t0 := hX.self_of_nhds
  have hVt0 : HasDerivAt V (A t0) t0 := hV.self_of_nhds
  have hcont : ContinuousAt X t0 := hXt0.continuousAt
  have hne : ∀ᶠ t in nhds t0, X t ≠ 0 := hcont.eventually_ne hX0
  have hall : ∀ᶠ t in nhds t0, HasDerivAt (fun t => ‖X t‖) (inner ℝ (X t) (V t) / ‖X t‖) t := by
    filter_upwards [hX, hne] with t h1 h2
    exact norm_curve_hasDerivAt h1 h2
  refine ⟨hall, ?_⟩
  have hN : HasDerivAt (fun t => inner ℝ (X t) (V t))
      (inner ℝ (X t0) (A t0) + inner ℝ (V t0) (V t0)) t0 :=
    hXt0.inner ℝ hVt0
  have hD : HasDerivAt (fun t => ‖X t‖) (inner ℝ (X t0) (V t0) / ‖X t0‖) t0 :=
    norm_curve_hasDerivAt hXt0 hX0
  have hDne : ‖X t0‖ ≠ 0 := norm_ne_zero_iff.2 hX0
  have hq := hN.div hD (by exact hDne)
  refine ⟨_, hq, ?_⟩
  set N := inner ℝ (X t0) (V t0) with hNdef
  set D := ‖X t0‖ with hDdef
  have hDpos : 0 < D := norm_pos_iff.2 hX0
  have hCS : N * N ≤ ‖X t0‖ ^ 2 * (inner ℝ (V t0) (V t0)) := by
    have := real_inner_mul_inner_self_le (X t0) (V t0)
    rw [real_inner_self_eq_norm_sq] at this
    exact this
  rw [show inner ℝ (‖X t0‖⁻¹ • X t0) (A t0) = inner ℝ (X t0) (A t0) / D by
    rw [real_inner_smul_left]; ring]
  have hkey : (((inner ℝ (X t0) (A t0) + inner ℝ (V t0) (V t0)) * D - N * (N / D)) / D ^ 2)
      = inner ℝ (X t0) (A t0) / D + (inner ℝ (V t0) (V t0) * D ^ 2 - N * N) / D ^ 3 := by
    field_simp
    ring
  rw [hkey]
  have : 0 ≤ (inner ℝ (V t0) (V t0) * D ^ 2 - N * N) / D ^ 3 := by
    apply div_nonneg _ (by positivity)
    have h := hCS
    rw [← hDdef] at h
    nlinarith [h, sq_nonneg D]
  linarith

theorem scale_second_deriv {ρ ρ1 : ℝ → ℝ} {K H t0 : ℝ} (hH : H ≠ 0)
    (hρ : ∀ᶠ t in nhds t0, HasDerivAt ρ (ρ1 t) t) (hρ1 : HasDerivAt ρ1 K t0) :
    deriv (deriv (fun u => ρ (u / H))) (H * t0) = K / H ^ 2 := by
  have ht0 : H * t0 / H = t0 := by field_simp
  have hT : Filter.Tendsto (fun u : ℝ => u / H) (nhds (H * t0)) (nhds t0) := by
    have hc : Continuous (fun u : ℝ => u / H) := continuous_id.div_const H
    have := hc.tendsto (H * t0)
    rwa [ht0] at this
  have hev : ∀ᶠ u in nhds (H * t0), HasDerivAt ρ (ρ1 (u / H)) (u / H) := hT.eventually hρ
  have hd : ∀ᶠ u in nhds (H * t0), HasDerivAt (fun u => ρ (u / H)) (ρ1 (u / H) * (1 / H)) u := by
    filter_upwards [hev] with u hu
    exact HasDerivAt.comp u hu ((hasDerivAt_id u).div_const H)
  have hder1 : deriv (fun u => ρ (u / H)) =ᶠ[nhds (H * t0)] fun u => ρ1 (u / H) * (1 / H) :=
    hd.mono fun u hu => hu.deriv
  rw [hder1.deriv_eq]
  have hρ1' : HasDerivAt ρ1 K (H * t0 / H) := by rw [ht0]; exact hρ1
  have hc : HasDerivAt (fun u => ρ1 (u / H)) (K * (1 / H)) (H * t0) :=
    HasDerivAt.comp (H * t0) hρ1' ((hasDerivAt_id _).div_const H)
  rw [(hc.mul_const (1 / H)).deriv]
  field_simp


variable {n : ℕ}

theorem radF_continuousAt (ν : ℕ) (s : ℝ) (hs : 0 < s) (z : E) (hz : z ≠ 0) :
    ContinuousAt (radF ν s) z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hh : ContinuousAt (radHh ν s) ‖z‖ := by
    unfold radHh
    exact ((ProfileFamily.cont ν s).continuousAt (Ioi_mem_nhds hr)).div continuousAt_id hr.ne'
  unfold radF
  exact (hh.comp continuous_norm.continuousAt).smul continuousAt_id

theorem dimAccel_eq_sum (p : StressParams) (hs : 0 < p.sigma) (a : StressPaths n) (t : ℝ)
    (i : Fin n) (hf : a.f t i = 0) :
    dimAccel p a t i = p.lam • ∑ j, radF p.N p.sigma (a.x t i - a.x t j) := by
  unfold dimAccel
  rw [hf, add_zero, Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    simp [radF]
  · rw [if_pos hij]
    exact force_identity p.N p.sigma p.lam (a.x t i - a.x t j)


theorem rpow_neg3_eq (b : ℝ) (hb : 0 < b) : b ^ (-3:ℝ) = (b ^ 3)⁻¹ := by
  rw [show (-3:ℝ) = -((3:ℕ):ℝ) by norm_num, rpow_neg_natish b hb 3]

theorem radF_norm_le_Cg (ν : ℕ) (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (w : E) :
    ‖radF ν s w‖ ≤ ProfileFamily.Cg := by
  unfold radF
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (radHh_nonneg ν s ‖w‖ (norm_nonneg w))]
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | h0
  · rw [← h0]; simp; exact (zero_lt_one.trans_le ProfileFamily.one_le).le
  · unfold radHh
    rw [div_mul_cancel₀ _ h0.ne']
    refine ((ProfileFamily.spec ν s hs hs1).le_env _ h0).trans ?_
    refine mul_le_of_le_one_right (zero_lt_one.trans_le ProfileFamily.one_le).le ?_
    rcases le_total ‖w‖ 1 with h1 | h1
    · exact (min_le_left _ _).trans (Real.rpow_le_one (norm_nonneg w) h1 (by linarith))
    · exact (min_le_right _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num))

theorem radF_chain (ν : ℕ) (s R : ℝ) (hs : 0 < s) (hs1 : s < 1) (hR : 0 < R) (z X : Pos)
    (hX : ‖X‖ ≤ R) (hz : 2 * R ≤ ‖z‖) (hz2 : 2 ≤ ‖z‖) :
    ‖radF ν s z - radF ν s (z - X)‖ ≤ ProfileFamily.Cg * (‖z‖ / 2) ^ (-3:ℝ) * ‖X‖ := by
  have hm1 : 1 ≤ ‖z‖ / 2 := by linarith
  set m := ‖z‖ / 2 with hm
  set N : ℕ := ⌈2 * R⌉₊ + 1 with hN
  have hNpos : (0:ℝ) < N := by rw [hN]; push_cast; positivity
  have hN2 : 2 * R ≤ (N:ℝ) := by
    rw [hN]; push_cast
    linarith [Nat.le_ceil (2 * R)]
  set p : ℕ → Pos := fun t => (z - X) + ((t:ℝ) / N) • X with hp
  have hp0 : p 0 = z - X := by simp [hp]
  have hpN : p N = z := by
    simp only [hp]
    rw [div_self hNpos.ne', one_smul, sub_add_cancel]
  have hnorm : ∀ t, t ≤ N → m ≤ ‖p t‖ := by
    intro t ht
    have hc1 : (t:ℝ) / N ≤ 1 := by
      rw [div_le_one hNpos]; exact_mod_cast ht
    have hc0 : (0:ℝ) ≤ (t:ℝ) / N := by positivity
    have h1 : z - p t = (1 - (t:ℝ) / N) • X := by
      simp only [hp]; rw [sub_smul, one_smul]; abel
    have h2 : ‖z - p t‖ ≤ R := by
      rw [h1, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_left (norm_nonneg X) (by linarith)).trans hX
    have h3 := norm_sub_norm_le z (p t)
    linarith
  have hstep : ∀ t, t < N → p (t+1) - p t = (1 / (N:ℝ)) • X := by
    intro t _
    simp only [hp]
    rw [add_sub_add_left_eq_sub, ← sub_smul]
    congr 1
    push_cast; ring
  have hstepn : ∀ t, t < N → ‖p (t+1) - p t‖ = ‖X‖ / N := by
    intro t ht
    rw [hstep t ht, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have hstepb : ∀ t, t < N → ‖p (t+1) - p t‖ ≤ 1/2 := by
    intro t ht
    rw [hstepn t ht, div_le_iff₀ hNpos]
    linarith
  have hsum : radF ν s z - radF ν s (z - X) = ∑ t ∈ Finset.range N, (radF ν s (p (t+1)) - radF ν s (p t)) := by
    have := Finset.sum_range_sub (fun t => radF ν s (p t)) N
    rw [hpN, hp0] at this
    exact this.symm
  have hterm : ∀ t ∈ Finset.range N, ‖radF ν s (p (t+1)) - radF ν s (p t)‖ ≤ ProfileFamily.Cg * m ^ (-3:ℝ) * (‖X‖ / N) := by
    intro t ht
    have ht' : t < N := Finset.mem_range.1 ht
    have hf := radF_far ν s m hs hs1 hm1 (p (t+1)) (p t) (hnorm (t+1) (Nat.succ_le_of_lt ht'))
      (hnorm t ht'.le) (hstepb t ht')
    rwa [hstepn t ht'] at hf
  calc ‖radF ν s z - radF ν s (z - X)‖
      = ‖∑ t ∈ Finset.range N, (radF ν s (p (t+1)) - radF ν s (p t))‖ := by rw [hsum]
    _ ≤ ∑ t ∈ Finset.range N, ‖radF ν s (p (t+1)) - radF ν s (p t)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.range N, ProfileFamily.Cg * m ^ (-3:ℝ) * (‖X‖ / N) := Finset.sum_le_sum hterm
    _ = ProfileFamily.Cg * m ^ (-3:ℝ) * ‖X‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hNne : (N:ℝ) ≠ 0 := hNpos.ne'
        field_simp

theorem radF_pointwise (ν : ℕ) (s R : ℝ) (hs : 0 < s) (hs1 : s < 1) (hR : 0 < R) (z X : Pos)
    (hX : ‖X‖ ≤ R) :
    ‖radF ν s z - radF ν s (z - X)‖ ≤
      (2 * ProfileFamily.Cg * (1 + (2*R+2))^3 + 64 * ProfileFamily.Cg * R) * (1 + ‖z‖) ^ (-3:ℝ) := by
  rw [rpow_neg3_eq _ (by positivity)]
  have hq0 : 0 ≤ ((1 + ‖z‖)^3)⁻¹ := by positivity
  have hCg0 : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  by_cases hz : ‖z‖ ≤ 2*R + 2
  · have hA : ‖radF ν s z - radF ν s (z - X)‖ ≤ 2 * ProfileFamily.Cg := by
      have := norm_sub_le (radF ν s z) (radF ν s (z - X))
      linarith [radF_norm_le_Cg ν s hs hs1 z, radF_norm_le_Cg ν s hs hs1 (z - X)]
    have hk : 1 ≤ (1 + (2*R+2))^3 * ((1 + ‖z‖)^3)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have : (1 + ‖z‖)^3 ≤ (1 + (2*R+2))^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      linarith
    have e : (2 * ProfileFamily.Cg * (1 + (2*R+2))^3 + 64 * ProfileFamily.Cg * R) * ((1 + ‖z‖)^3)⁻¹
        = 2 * ProfileFamily.Cg * ((1 + (2*R+2))^3 * ((1 + ‖z‖)^3)⁻¹) + 64 * ProfileFamily.Cg * R * ((1 + ‖z‖)^3)⁻¹ := by ring
    rw [e]
    have hpos : 0 ≤ 64 * ProfileFamily.Cg * R * ((1 + ‖z‖)^3)⁻¹ := mul_nonneg (by positivity) hq0
    nlinarith [mul_le_mul_of_nonneg_left hk (by positivity : (0:ℝ) ≤ 2 * ProfileFamily.Cg)]
  · push_neg at hz
    have hz1 : 2 * R ≤ ‖z‖ := by linarith
    have hz2 : 2 ≤ ‖z‖ := by linarith
    have hC := radF_chain ν s R hs hs1 hR z X hX hz1 hz2
    have hm : (‖z‖ / 2) ^ (-3:ℝ) ≤ 64 * ((1 + ‖z‖)^3)⁻¹ := by
      rw [rpow_neg3_eq _ (by positivity)]
      have h2 : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
      have h3 : (1 + ‖z‖)^3 ≤ (2 * ‖z‖)^3 := pow_le_pow_left₀ (by positivity) h2 3
      have e2 : (2 * ‖z‖)^3 = 64 * (‖z‖ / 2)^3 := by ring
      have hb : (1 + ‖z‖)^3 ≤ 64 * (‖z‖ / 2)^3 := by linarith
      have hb' : 0 < (1 + ‖z‖)^3 := by positivity
      have ha : 0 < (‖z‖ / 2)^3 := by positivity
      have h64 : ((64:ℝ) * (‖z‖ / 2)^3)⁻¹ ≤ ((1 + ‖z‖)^3)⁻¹ := inv_anti₀ hb' hb
      have e3 : ((‖z‖ / 2)^3)⁻¹ = 64 * ((64:ℝ) * (‖z‖ / 2)^3)⁻¹ := by
        field_simp
      rw [e3]
      linarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hm hCg0.le) hX
      (norm_nonneg _) (by positivity)
    have h4 : ProfileFamily.Cg * (64 * ((1 + ‖z‖)^3)⁻¹) * R = 64 * ProfileFamily.Cg * R * ((1 + ‖z‖)^3)⁻¹ := by ring
    have hAq : 0 ≤ 2 * ProfileFamily.Cg * ((1 + (2*R+2))^3 * ((1 + ‖z‖)^3)⁻¹) := by positivity
    have e : (2 * ProfileFamily.Cg * (1 + (2*R+2))^3 + 64 * ProfileFamily.Cg * R) * ((1 + ‖z‖)^3)⁻¹
        = 2 * ProfileFamily.Cg * ((1 + (2*R+2))^3 * ((1 + ‖z‖)^3)⁻¹) + 64 * ProfileFamily.Cg * R * ((1 + ‖z‖)^3)⁻¹ := by ring
    rw [e]
    linarith [hC, h2, h4, hAq]

theorem dimAccel_prefix_eq {n N : ℕ} (p : StressParams) (a : StressPaths n)
    (full : StressPaths N) (emb : Fin n ↪ Fin N) (t : ℝ) (i : Fin n)
    (hx : ∀ k, a.x t k = full.x t (emb k))
    (hfa : a.f t i = ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range emb),
      dimForce p (relR full t (emb i) j) • relN full t (emb i) j)
    (hff : full.f t (emb i) = 0) :
    dimAccel p a t i = dimAccel p full t (emb i) := by
  unfold dimAccel
  rw [hfa, hff, add_zero]
  have himg : (Finset.univ.filter (fun j : Fin n => i ≠ j)).image emb
      = (Finset.univ.filter (fun j' : Fin N => emb i ≠ j')).filter (fun j' => j' ∈ Set.range emb) := by
    ext j'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨fun h => hj (emb.injective h), j, rfl⟩
    · rintro ⟨hne, j, rfl⟩
      exact ⟨j, fun h => hne (by rw [h]), rfl⟩
  have e1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≠ j),
      dimForce p (relR a t i j) • relN a t i j
      = ∑ j' ∈ (Finset.univ.filter (fun j' : Fin N => emb i ≠ j')).filter (fun j' => j' ∈ Set.range emb),
          dimForce p (relR full t (emb i) j') • relN full t (emb i) j' := by
    rw [← himg, Finset.sum_image (fun x _ y _ h => emb.injective h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [relR, relX, relN, hx]
  have e2 : ∑ j' ∈ Finset.univ.filter (fun j' : Fin N => emb i ≠ j'),
      dimForce p (relR full t (emb i) j') • relN full t (emb i) j'
      = ∑ j' ∈ (Finset.univ.filter (fun j' : Fin N => emb i ≠ j')).filter (fun j' => j' ∈ Set.range emb),
          dimForce p (relR full t (emb i) j') • relN full t (emb i) j'
        + ∑ j' ∈ (Finset.univ.filter (fun j' : Fin N => emb i ≠ j')).filter (fun j' => j' ∉ Set.range emb),
          dimForce p (relR full t (emb i) j') • relN full t (emb i) j' :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have e3 : (Finset.univ.filter (fun j' : Fin N => emb i ≠ j')).filter (fun j' => j' ∉ Set.range emb)
      = Finset.univ.filter (fun j' : Fin N => j' ∉ Set.range emb) := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun e => h (e ▸ ⟨i, rfl⟩), h⟩
  rw [e1, e2, e3]

end RepulsiveChaos
