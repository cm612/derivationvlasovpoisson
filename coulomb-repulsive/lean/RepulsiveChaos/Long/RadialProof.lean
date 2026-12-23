module

public import RepulsiveChaos.Long.Observations
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section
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

noncomputable def radHh (s r : ℝ) : ℝ := min (r ^ (-s)) (r ^ (-3:ℝ))

noncomputable def radF (s : ℝ) (z : E) : E := radHh s ‖z‖ • z

theorem radHh_of_le_one (s r : ℝ) (hs : 0 < s) (hs1 : s < 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    radHh s r = r ^ (-s) := by
  unfold radHh
  apply min_eq_left
  exact Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by linarith)

theorem radHh_of_one_le (s r : ℝ) (hs : 0 < s) (hs1 : s < 1) (hr1 : 1 ≤ r) :
    radHh s r = r ^ (-3:ℝ) := by
  unfold radHh
  apply min_eq_right
  exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)

/-- `(lam * min (r^(1-s)) (r^(-2))) • (r⁻¹ • z) = lam • radF s z` with `r = ‖z‖`. -/
theorem force_identity (s lam : ℝ) (hs : 0 < s) (z : E) :
    (lam * min (‖z‖ ^ (1 - s)) (‖z‖ ^ (-2:ℝ))) • (‖z‖⁻¹ • z) = lam • radF s z := by
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
  · have : z = 0 := norm_eq_zero.1 h0.symm
    subst this
    simp [radF]
  · have hr := hpos
    have e1 : ‖z‖ ^ (1 - s) = ‖z‖ * ‖z‖ ^ (-s) := rpow_one_sub s _ hr
    have e2 : ‖z‖ ^ (-2:ℝ) = ‖z‖ * ‖z‖ ^ (-3:ℝ) := by
      rw [show (-2:ℝ) = 1 + -3 by norm_num, Real.rpow_add hr, Real.rpow_one]
    rw [e1, e2, ← mul_min_of_nonneg _ _ hr.le]
    unfold radF radHh
    rw [smul_smul]
    have hz : lam * (‖z‖ * min (‖z‖ ^ (-s)) (‖z‖ ^ (-3:ℝ))) * ‖z‖⁻¹ = lam * min (‖z‖ ^ (-s)) (‖z‖ ^ (-3:ℝ)) := by
      field_simp
    rw [hz, smul_smul]

/-- Lipschitz bound for `rpow` on `[m, ∞)`. -/
theorem rpow_diff_le (α m p q : ℝ) (hα : α ≤ 0) (hm : 0 < m) (hmp : m ≤ p) (hpq : p ≤ q) :
    |p ^ α - q ^ α| ≤ -α * m ^ (α - 1) * (q - p) := by
  rcases eq_or_lt_of_le hpq with h | h
  · subst h; simp
  have hp0 : 0 < p := lt_of_lt_of_le hm hmp
  have hcont : ContinuousOn (fun x : ℝ => x ^ α) (Set.Icc p q) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x α (Or.inl (by linarith [hx.1]))).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo p q, HasDerivAt (fun x : ℝ => x ^ α) (α * x ^ (α - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ α)
    (fun x : ℝ => α * x ^ (α - 1)) h hcont hderiv
  have hξpos : 0 < ξ := by linarith [hξ.1]
  have hmξ : m ^ (α - 1) ≥ ξ ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos hm (by linarith [hξ.1, hmp]) (by linarith)
  have hsl : q ^ α - p ^ α = α * ξ ^ (α - 1) * (q - p) := by
    have hne : q - p ≠ 0 := by linarith
    field_simp at hξeq
    linarith [hξeq]
  have hA : 0 ≤ -α := by linarith
  have hB : 0 ≤ ξ ^ (α - 1) := Real.rpow_nonneg hξpos.le _
  have hqp : 0 ≤ q - p := by linarith
  have habs : |α * ξ ^ (α - 1) * (q - p)| = -α * ξ ^ (α - 1) * (q - p) := by
    rw [abs_of_nonpos]
    · ring
    · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hB) hqp
  rw [abs_sub_comm, hsl, habs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmξ hA) hqp


theorem radHh_nonneg (s r : ℝ) (hr : 0 ≤ r) : 0 ≤ radHh s r :=
  le_min (Real.rpow_nonneg hr _) (Real.rpow_nonneg hr _)

theorem radHh_lip (s m p q : ℝ) (hs : 0 < s) (hs1 : s < 1) (hm : 0 < m) (hmp : m ≤ p)
    (hpq : p ≤ q) :
    |radHh s p - radHh s q| ≤ (s * m ^ (-s - 1) + 3 * m ^ (-4:ℝ)) * (q - p) := by
  have h1 := rpow_diff_le (-s) m p q (by linarith) hm hmp hpq
  have h2 := rpow_diff_le (-3) m p q (by norm_num) hm hmp hpq
  rw [neg_neg] at h1
  have e : -(-3:ℝ) * m ^ ((-3:ℝ) - 1) = 3 * m ^ (-4:ℝ) := by norm_num
  rw [e] at h2
  have hq : 0 ≤ q - p := by linarith
  have hB0 : 0 ≤ 3 * m ^ (-4:ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg hm.le _)
  have hA0 : 0 ≤ s * m ^ (-s - 1) := mul_nonneg hs.le (Real.rpow_nonneg hm.le _)
  unfold radHh
  calc |min (p ^ (-s)) (p ^ (-3:ℝ)) - min (q ^ (-s)) (q ^ (-3:ℝ))|
      ≤ max |p ^ (-s) - q ^ (-s)| |p ^ (-3:ℝ) - q ^ (-3:ℝ)| := abs_min_sub_min_le_max _ _ _ _
    _ ≤ (s * m ^ (-s - 1) + 3 * m ^ (-4:ℝ)) * (q - p) := by
        apply max_le
        · nlinarith [mul_nonneg hB0 hq, mul_nonneg hA0 hq]
        · nlinarith [mul_nonneg hB0 hq, mul_nonneg hA0 hq]

theorem radF_sub_norm (s : ℝ) (x y : E) :
    ‖radF s x - radF s y‖ ≤ |radHh s ‖x‖| * ‖x - y‖ + |radHh s ‖x‖ - radHh s ‖y‖| * ‖y‖ := by
  have e : radF s x - radF s y =
      radHh s ‖x‖ • (x - y) + (radHh s ‖x‖ - radHh s ‖y‖) • y := by
    unfold radF
    simp only [smul_sub, sub_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

theorem radF_eq_g (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (z : E) (hz : ‖z‖ ≤ 1) :
    radF s z = ‖z‖ ^ (-s) • z := by
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
  · have : z = 0 := norm_eq_zero.1 h0.symm
    subst this
    simp [radF]
  · unfold radF
    rw [radHh_of_le_one s ‖z‖ hs hs1 hpos hz]


theorem rpow_neg_natish (b : ℝ) (hb : 0 < b) (k : ℕ) : b ^ (-(k:ℝ)) = ((b ^ k))⁻¹ := by
  rw [Real.rpow_neg hb.le, Real.rpow_natCast]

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

theorem radHh_ann (s p : ℝ) (hs : 0 < s) (hs1 : s < 1) (hp1 : 1/4 ≤ p) :
    radHh s p ≤ 4 := by
  unfold radHh
  refine (min_le_left _ _).trans ?_
  have h1 : p ^ (-s) ≤ (1/4:ℝ) ^ (-s) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hp1 (by linarith)
  have h2 : (1/4:ℝ) ^ (-s) ≤ (1/4:ℝ) ^ (-1:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  have h3 : (1/4:ℝ) ^ (-1:ℝ) = 4 := by
    rw [Real.rpow_neg_one]; norm_num
  linarith

theorem radHh_lip_ann (s p q : ℝ) (hs : 0 < s) (hs1 : s < 1) (hp : 1/4 ≤ p) (hq : 1/4 ≤ q)
    (hpq : p ≤ q) : |radHh s p - radHh s q| ≤ 800 * (q - p) := by
  have hm : (0:ℝ) < 1/4 := by norm_num
  have hl := radHh_lip s (1/4) p q hs hs1 hm hp hpq
  have e1 : (1/4:ℝ) ^ (-s - 1) ≤ 16 := by
    have : (1/4:ℝ) ^ (-s - 1) ≤ (1/4:ℝ) ^ (-2:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h16 : (1/4:ℝ) ^ (-2:ℝ) = 16 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    linarith
  have e2 : (1/4:ℝ) ^ (-4:ℝ) = 256 := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  have hpos : 0 ≤ (1/4:ℝ) ^ (-s - 1) := Real.rpow_nonneg (by norm_num) _
  have hq' : 0 ≤ q - p := by linarith
  have hcoef : s * (1/4:ℝ) ^ (-s - 1) + 3 * (1/4:ℝ) ^ (-4:ℝ) ≤ 800 := by
    rw [e2]
    nlinarith
  calc |radHh s p - radHh s q| ≤ (s * (1/4:ℝ) ^ (-s - 1) + 3 * (1/4:ℝ) ^ (-4:ℝ)) * (q - p) := hl
    _ ≤ 800 * (q - p) := mul_le_mul_of_nonneg_right hcoef hq'

theorem radF_lip_ann (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (x y : E) (hx1 : 1/4 ≤ ‖x‖)
    (hx2 : ‖x‖ ≤ 5) (hy1 : 1/4 ≤ ‖y‖) (hy2 : ‖y‖ ≤ 5) :
    ‖radF s x - radF s y‖ ≤ 4100 * ‖x - y‖ := by
  refine (radF_sub_norm s x y).trans ?_
  have hA : |radHh s ‖x‖| ≤ 4 := by
    rw [abs_of_nonneg (radHh_nonneg s _ (norm_nonneg x))]
    exact radHh_ann s _ hs hs1 hx1
  have hB : |radHh s ‖x‖ - radHh s ‖y‖| ≤ 800 * ‖x - y‖ := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · have := radHh_lip_ann s ‖x‖ ‖y‖ hs hs1 hx1 hy1 h
      have h2 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
        linarith [abs_norm_sub_norm_le x y, neg_abs_le (‖x‖ - ‖y‖)]
      linarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 800 by norm_num)]
    · have := radHh_lip_ann s ‖y‖ ‖x‖ hs hs1 hy1 hx1 h
      have h2 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := by
        linarith [abs_norm_sub_norm_le x y, le_abs_self (‖x‖ - ‖y‖)]
      rw [abs_sub_comm]
      linarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 800 by norm_num)]
  have hD := norm_nonneg (x - y)
  have hYn := norm_nonneg y
  nlinarith [mul_le_mul_of_nonneg_left hA hD, mul_le_mul_of_nonneg_left hB hYn,
    mul_le_mul_of_nonneg_right hy2 hD]


theorem radF_far_core (s m : ℝ) (hs : 0 < s) (hs1 : s < 1) (hm1 : 1 ≤ m) (x y : E)
    (hxy : ‖x‖ ≤ ‖y‖) (hmx : m ≤ ‖x‖) (hd : ‖x - y‖ ≤ 1/2) :
    ‖radF s x - radF s y‖ ≤ 6 * m ^ (-3:ℝ) * ‖x - y‖ := by
  set p := ‖x‖ with hpdef
  set q := ‖y‖ with hqdef
  have hp1 : 1 ≤ p := le_trans hm1 hmx
  have hm0 : 0 < m := by linarith
  have hp0 : 0 < p := by linarith
  have hqp : q - p ≤ ‖x - y‖ := by
    have h1 := abs_norm_sub_norm_le y x
    rw [norm_sub_rev] at h1
    linarith [le_abs_self (q - p), abs_sub_comm q p]
  have hqp0 : 0 ≤ q - p := by linarith
  have hq32 : q ≤ 3 / 2 * p := by linarith
  have hx' : radHh s p = p ^ (-3:ℝ) := radHh_of_one_le s p hs hs1 hp1
  have hy' : radHh s q = q ^ (-3:ℝ) := radHh_of_one_le s q hs hs1 (by linarith)
  have hl := rpow_diff_le (-3) p p q (by norm_num) hp0 le_rfl hxy
  have e : -(-3:ℝ) * p ^ ((-3:ℝ) - 1) = 3 * p ^ (-4:ℝ) := by norm_num
  rw [e] at hl
  have hA : p ^ (-3:ℝ) = p ^ (-4:ℝ) * p := by
    rw [show (-3:ℝ) = -4 + 1 by norm_num, Real.rpow_add hp0, Real.rpow_one]
  have hpD : p ^ (-3:ℝ) ≤ m ^ (-3:ℝ) :=
    Real.rpow_le_rpow_of_nonpos hm0 hmx (by norm_num)
  have hP4 : 0 ≤ p ^ (-4:ℝ) := Real.rpow_nonneg hp0.le _
  have hD : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hB : 0 ≤ m ^ (-3:ℝ) := Real.rpow_nonneg hm0.le _
  have hA0 : 0 ≤ p ^ (-3:ℝ) := Real.rpow_nonneg hp0.le _
  rw [← hpdef, ← hqdef] at *
  have hrad : ‖radF s x - radF s y‖ ≤ |radHh s p| * ‖x - y‖ + |radHh s p - radHh s q| * q :=
    radF_sub_norm s x y
  rw [hx', hy', abs_of_nonneg hA0] at hrad
  have hl' : |p ^ (-3:ℝ) - q ^ (-3:ℝ)| ≤ 3 * p ^ (-4:ℝ) * (q - p) := hl
  have t1 : p ^ (-3:ℝ) * ‖x - y‖ ≤ m ^ (-3:ℝ) * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right hpD hD
  have t2 : |p ^ (-3:ℝ) - q ^ (-3:ℝ)| * q ≤ 9 / 2 * m ^ (-3:ℝ) * (q - p) := by
    have hq0 : 0 ≤ q := by linarith
    have s1 : |p ^ (-3:ℝ) - q ^ (-3:ℝ)| * q ≤ 3 * p ^ (-4:ℝ) * (q - p) * q :=
      mul_le_mul_of_nonneg_right hl' hq0
    have s2 : 3 * p ^ (-4:ℝ) * (q - p) * q ≤ 3 * p ^ (-4:ℝ) * (q - p) * (3 / 2 * p) := by
      apply mul_le_mul_of_nonneg_left hq32
      exact mul_nonneg (mul_nonneg (by norm_num) hP4) hqp0
    have s3 : 3 * p ^ (-4:ℝ) * (q - p) * (3 / 2 * p) = 9 / 2 * p ^ (-3:ℝ) * (q - p) := by
      rw [hA]; ring
    have s4 : 9 / 2 * p ^ (-3:ℝ) * (q - p) ≤ 9 / 2 * m ^ (-3:ℝ) * (q - p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpD (by norm_num)) hqp0
    linarith
  have t3 : 9 / 2 * m ^ (-3:ℝ) * (q - p) ≤ 9 / 2 * m ^ (-3:ℝ) * ‖x - y‖ :=
    mul_le_mul_of_nonneg_left hqp (by positivity)
  nlinarith [mul_nonneg hB hD]

theorem radF_far (s m : ℝ) (hs : 0 < s) (hs1 : s < 1) (hm1 : 1 ≤ m) (x y : E)
    (hmx : m ≤ ‖x‖) (hmy : m ≤ ‖y‖) (hd : ‖x - y‖ ≤ 1/2) :
    ‖radF s x - radF s y‖ ≤ 6 * m ^ (-3:ℝ) * ‖x - y‖ := by
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact radF_far_core s m hs hs1 hm1 x y h hmx hd
  · have := radF_far_core s m hs hs1 hm1 y x h hmy (by rw [norm_sub_rev]; exact hd)
    rw [norm_sub_rev (radF s x), norm_sub_rev x y]
    exact this


/-- The pairwise term `⟨n, F(z) - F(z - X)⟩` with `n = X/‖X‖`. -/
noncomputable def radT (s : ℝ) (X z : E) : ℝ :=
  inner ℝ (‖X‖⁻¹ • X) (radF s z - radF s (z - X))

theorem radT_near (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (X z : E) (hX : 0 < ‖X‖)
    (hXr : ‖X‖ ≤ 1/4) (hz : ‖z‖ ≤ ‖X‖) :
    (1 - s) * 2 ^ (-s) * ‖X‖ ^ (1 - s) ≤ radT s X z := by
  unfold radT
  have hz1 : ‖z‖ ≤ 1 := by linarith
  have hw : ‖z - X‖ ≤ 2 * ‖X‖ := by have := norm_sub_le z X; linarith
  have hw1 : ‖z - X‖ ≤ 1 := by linarith
  rw [radF_eq_g s hs hs1 z hz1, radF_eq_g s hs hs1 (z - X) hw1]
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

theorem radT_mid (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (X z : E) (hX : 0 < ‖X‖)
    (hXr : ‖X‖ ≤ 1/4) (hz1 : ‖X‖ < ‖z‖) (hz2 : ‖z‖ ≤ 1/2) :
    0 ≤ radT s X z := by
  unfold radT
  have hz1' : ‖z‖ ≤ 1 := by linarith
  have hw : ‖z - X‖ ≤ 3 / 4 := by have := norm_sub_le z X; linarith
  have hw1 : ‖z - X‖ ≤ 1 := by linarith
  rw [radF_eq_g s hs hs1 z hz1', radF_eq_g s hs hs1 (z - X) hw1]
  have sm := strong_mono s (3 / 4) hs hs1 (by norm_num) z (z - X) (by linarith) hw
  rw [sub_sub_cancel] at sm
  set v := ‖z‖ ^ (-s) • z - ‖z - X‖ ^ (-s) • (z - X) with hv
  rw [real_inner_smul_left, ← real_inner_comm X v]
  have hnn : 0 ≤ (1 - s) * (3 / 4 : ℝ) ^ (-s) * ‖X‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)) (sq_nonneg _)
  exact mul_nonneg (inv_nonneg.2 hX.le) (le_trans hnn sm)

theorem radT_far (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (X z : E) (hX : 0 < ‖X‖)
    (hXr : ‖X‖ ≤ 1/4) (hz : 1/2 < ‖z‖) :
    -(600000 * ‖X‖ * (1 + ‖z‖) ^ (-3:ℝ)) ≤ radT s X z := by
  unfold radT
  have hn : ‖‖X‖⁻¹ • X‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hX), inv_mul_cancel₀ hX.ne']
  have hcs := abs_real_inner_le_norm (‖X‖⁻¹ • X) (radF s z - radF s (z - X))
  rw [hn, one_mul] at hcs
  have hsub : z - (z - X) = X := sub_sub_cancel z X
  have hpos : 0 ≤ (1 + ‖z‖) ^ (-3:ℝ) := Real.rpow_nonneg (by positivity) _
  have hKnn : 0 ≤ 600000 * ‖X‖ * (1 + ‖z‖) ^ (-3:ℝ) := by positivity
  have hv : ‖radF s z - radF s (z - X)‖ ≤ 600000 * ‖X‖ * (1 + ‖z‖) ^ (-3:ℝ) := by
    rcases le_total ‖z‖ 4 with h4 | h4
    · have hA := radF_lip_ann s hs hs1 z (z - X) (by linarith) (by linarith)
        (by have := norm_sub_norm_le z X; linarith) (by have := norm_sub_le z X; linarith)
      rw [hsub] at hA
      have h5 : (5:ℝ) ^ (-3:ℝ) ≤ (1 + ‖z‖) ^ (-3:ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      rw [rpow_neg3_five] at h5
      nlinarith [norm_nonneg X]
    · have hm1 : (1:ℝ) ≤ ‖z‖ / 2 := by linarith
      have hB := radF_far s (‖z‖ / 2) hs hs1 hm1 z (z - X) (by linarith)
        (by have := norm_sub_norm_le z X; linarith) (by rw [hsub]; linarith)
      rw [hsub] at hB
      have hc := rpow_neg3_compare (‖z‖ / 2) hm1
      have e2 : 1 + 2 * (‖z‖ / 2) = 1 + ‖z‖ := by ring
      rw [e2] at hc
      have hXnn := norm_nonneg X
      nlinarith [mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hXnn)]
  linarith [neg_abs_le (inner ℝ (‖X‖⁻¹ • X) (radF s z - radF s (z - X))), abs_le.1 hcs]

theorem radT_lower (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (X z : E) (hX : 0 < ‖X‖)
    (hXr : ‖X‖ ≤ 1/4) :
    (1 - s) * 2 ^ (-s) * ‖X‖ ^ (1 - s) * (if ‖z‖ ≤ ‖X‖ then 1 else 0)
      - 600000 * ‖X‖ * (1 + ‖z‖) ^ (-3:ℝ) * (if z = 0 then 0 else 1)
      ≤ radT s X z := by
  by_cases hzX : ‖z‖ ≤ ‖X‖
  · rw [if_pos hzX, mul_one]
    have hnear := radT_near s hs hs1 X z hX hXr hzX
    have hnn : 0 ≤ 600000 * ‖X‖ * (1 + ‖z‖) ^ (-3:ℝ) * (if z = 0 then 0 else 1) := by
      apply mul_nonneg (by positivity)
      split_ifs <;> norm_num
    linarith
  · rw [if_neg hzX]
    have hz0 : z ≠ 0 := fun h => hzX (by rw [h, norm_zero]; exact hX.le)
    rw [if_neg hz0]
    have hKnn : 0 ≤ 600000 * ‖X‖ * (1 + ‖z‖) ^ (-3:ℝ) := by positivity
    by_cases h2 : ‖z‖ ≤ 1/2
    · have hmid := radT_mid s hs hs1 X z hX hXr (lt_of_not_ge hzX) h2
      simp only [mul_zero, zero_sub, mul_one]
      linarith
    · have hfar := radT_far s hs hs1 X z hX hXr (lt_of_not_ge h2)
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


theorem contOn_finset_sum_gen {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (S : Set ℝ)
    (h : ∀ j, ContinuousOn (f j) S) : ContinuousOn (fun t => ∑ j ∈ s, f j t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

section Link

variable {n : ℕ}

theorem radF_continuousAt (s : ℝ) (hs : 0 < s) (z : E) (hz : z ≠ 0) :
    ContinuousAt (radF s) z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hh : ContinuousAt (radHh s) ‖z‖ := by
    unfold radHh
    exact Filter.Tendsto.min
      (ContinuousAt.rpow_const continuousAt_id (Or.inl hr.ne'))
      (ContinuousAt.rpow_const continuousAt_id (Or.inl hr.ne'))
  unfold radF
  exact (hh.comp continuous_norm.continuousAt).smul continuousAt_id

theorem dimAccel_eq_sum (p : StressParams) (hs : 0 < p.sigma) (a : StressPaths n) (t : ℝ)
    (i : Fin n) (hf : a.f t i = 0) :
    dimAccel p a t i = p.lam • ∑ j, radF p.sigma (a.x t i - a.x t j) := by
  unfold dimAccel
  rw [hf, add_zero, Finset.sum_filter, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    simp [radF]
  · rw [if_pos hij]
    exact force_identity p.sigma p.lam hs (a.x t i - a.x t j)

theorem dimAccel_continuousOn (p : StressParams) (hs : 0 < p.sigma) (a : StressPaths n)
    (hf : ∀ t ∈ Icc 0 p.T, ∀ i, a.f t i = 0)
    (hx : ∀ i, ContinuousOn (fun t => a.x t i) (Icc 0 p.T))
    (hd : ∀ t ∈ Icc 0 p.T, ∀ i j, i ≠ j → 0 < relR a t i j) (i : Fin n) :
    ContinuousOn (fun t => dimAccel p a t i) (Icc 0 p.T) := by
  have hcongr : ∀ t ∈ Icc 0 p.T, dimAccel p a t i
      = p.lam • ∑ j, radF p.sigma (a.x t i - a.x t j) :=
    fun t ht => dimAccel_eq_sum p hs a t i (hf t ht i)
  refine ContinuousOn.congr ?_ hcongr
  have hterm : ∀ j, ContinuousOn (fun t => radF p.sigma (a.x t i - a.x t j)) (Icc 0 p.T) := by
    intro j
    by_cases hij : i = j
    · subst hij
      have : (fun t => radF p.sigma (a.x t i - a.x t i)) = fun _ => (0:Pos) := by
        funext t
        simp [radF]
      rw [this]
      exact continuousOn_const
    · intro t ht
      have hne : a.x t i - a.x t j ≠ 0 := by
        intro h
        have h1 := hd t ht i j hij
        unfold relR relX at h1
        rw [h, norm_zero] at h1
        exact lt_irrefl _ h1
      have hsub : ContinuousWithinAt (fun t => a.x t i - a.x t j) (Icc 0 p.T) t :=
        (hx i t ht).sub (hx j t ht)
      have hg : ContinuousAt (radF p.sigma) (a.x t i - a.x t j) :=
        radF_continuousAt p.sigma hs _ hne
      exact ContinuousAt.comp_continuousWithinAt (f := fun t => a.x t i - a.x t j) hg hsub
  have hsum : ContinuousOn (fun t => ∑ j, radF p.sigma (a.x t i - a.x t j)) (Icc 0 p.T) :=
    contOn_finset_sum_gen Finset.univ (fun j t => radF p.sigma (a.x t i - a.x t j)) _ hterm
  exact hsum.const_smul p.lam

theorem vel_hasDerivAt (p : StressParams) (hs : 0 < p.sigma) (a : StressPaths n) (i : Fin n)
    (t0 : ℝ) (ht0 : t0 ∈ Ioo 0 p.T)
    (hf : ∀ t ∈ Icc 0 p.T, ∀ i, a.f t i = 0)
    (hx : ∀ i, ContinuousOn (fun t => a.x t i) (Icc 0 p.T))
    (hd : ∀ t ∈ Icc 0 p.T, ∀ i j, i ≠ j → 0 < relR a t i j)
    (hv : ∀ t ∈ Icc 0 p.T, a.v t i = a.v 0 i + ∫ u in Icc 0 t, dimAccel p a u i) :
    HasDerivAt (fun t => a.v t i) (dimAccel p a t0 i) t0 := by
  have hcont := dimAccel_continuousOn p hs a hf hx hd i
  have hIcc : Ioo 0 p.T ⊆ Icc 0 p.T := Ioo_subset_Icc_self
  have hint : ∀ t ∈ Icc 0 p.T, ∫ u in Icc 0 t, dimAccel p a u i
      = ∫ u in (0:ℝ)..t, dimAccel p a u i := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1, integral_Icc_eq_integral_Ioc]
  have hII : IntervalIntegrable (fun u => dimAccel p a u i) volume 0 t0 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht0.1.le]
    exact hcont.mono (Icc_subset_Icc le_rfl ht0.2.le)
  have hmeas := (hcont.mono hIcc).stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo t0 ht0
  have hC : ContinuousAt (fun u => dimAccel p a u i) t0 :=
    hcont.continuousAt (Icc_mem_nhds ht0.1 ht0.2)
  have hD : HasDerivAt (fun t => ∫ u in (0:ℝ)..t, dimAccel p a u i) (dimAccel p a t0 i) t0 :=
    intervalIntegral.integral_hasDerivAt_right hII hmeas hC
  have hev : (fun t => a.v t i) =ᶠ[nhds t0]
      fun t => a.v 0 i + ∫ u in (0:ℝ)..t, dimAccel p a u i := by
    filter_upwards [Ioo_mem_nhds ht0.1 ht0.2] with t ht
    rw [hv t (hIcc ht), hint t (hIcc ht)]
  have h2 := (hasDerivAt_const t0 (a.v 0 i)).add hD
  rw [zero_add] at h2
  exact h2.congr_of_eventuallyEq hev

theorem pair_second (p : StressParams) (hs : 0 < p.sigma) (F : StressPaths p.N)
    (I L : Fin p.N) (hIL : I ≠ L) (t0 : ℝ) (ht0 : t0 ∈ Ioo 0 p.T)
    (hf : ∀ t ∈ Icc 0 p.T, ∀ i, F.f t i = 0)
    (hx : ∀ i, ContinuousOn (fun t => F.x t i) (Icc 0 p.T))
    (hd : ∀ t ∈ Icc 0 p.T, ∀ i j, i ≠ j → 0 < relR F t i j)
    (hv : ∀ t ∈ Icc 0 p.T, ∀ i, F.v t i = F.v 0 i + ∫ u in Icc 0 t, dimAccel p F u i)
    (hW : ∀ t ∈ Icc 0 p.T, ∀ i, HasDerivWithinAt (fun u => F.x u i) (F.v t i) (Icc 0 p.T) t) :
    (∀ᶠ t in nhds t0, HasDerivAt (fun t => ‖F.x t I - F.x t L‖)
        (inner ℝ (F.x t I - F.x t L) (F.v t I - F.v t L) / ‖F.x t I - F.x t L‖) t) ∧
    ∃ K : ℝ, HasDerivAt (fun t => inner ℝ (F.x t I - F.x t L) (F.v t I - F.v t L) / ‖F.x t I - F.x t L‖) K t0 ∧
      p.lam * ∑ j, radT p.sigma (F.x t0 I - F.x t0 L) (F.x t0 I - F.x t0 j) ≤ K := by
  have hIcc : Ioo 0 p.T ⊆ Icc 0 p.T := Ioo_subset_Icc_self
  have hpos : 0 < relR F t0 I L := hd t0 (hIcc ht0) I L hIL
  have hX0 : F.x t0 I - F.x t0 L ≠ 0 := by
    intro h
    unfold relR relX at hpos
    rw [h, norm_zero] at hpos
    exact lt_irrefl _ hpos
  have hXd : ∀ᶠ t in nhds t0, HasDerivAt (fun t => F.x t I - F.x t L) (F.v t I - F.v t L) t := by
    filter_upwards [Ioo_mem_nhds ht0.1 ht0.2] with t ht
    exact ((hW t (hIcc ht) I).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub
      ((hW t (hIcc ht) L).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hVd : ∀ᶠ t in nhds t0, HasDerivAt (fun t => F.v t I - F.v t L)
      (dimAccel p F t I - dimAccel p F t L) t := by
    filter_upwards [Ioo_mem_nhds ht0.1 ht0.2] with t ht
    exact (vel_hasDerivAt p hs F I t ht (fun t ht i => hf t ht i) hx hd
        (fun t ht => hv t ht I)).sub
      (vel_hasDerivAt p hs F L t ht (fun t ht i => hf t ht i) hx hd (fun t ht => hv t ht L))
  obtain ⟨hall, K, hK, hKle⟩ := curve_second_ge hXd hVd hX0
  refine ⟨hall, K, hK, ?_⟩
  refine le_trans ?_ hKle
  apply le_of_eq
  have hw : ∀ j, (F.x t0 I - F.x t0 j) - (F.x t0 I - F.x t0 L) = F.x t0 L - F.x t0 j :=
    fun j => sub_sub_sub_cancel_left _ _ _
  rw [dimAccel_eq_sum p hs F t0 I (hf t0 (hIcc ht0) I),
    dimAccel_eq_sum p hs F t0 L (hf t0 (hIcc ht0) L)]
  unfold radT
  simp only [hw, inner_sub_right, real_inner_smul_right, inner_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

end Link

variable {n : ℕ}

theorem radial_sum_lower (s : ℝ) (hs : 0 < s) (hs1 : s < 1) {N : ℕ} (x : Fin N → E)
    (I L : Fin N) (hX : 0 < ‖x I - x L‖) (hX4 : ‖x I - x L‖ ≤ 1/4)
    (hd : ∀ j, I ≠ j → 0 < ‖x I - x j‖) :
    (1 - s) * (2:ℝ) ^ (-s) * ‖x I - x L‖ ^ (1 - s) *
        ((Finset.univ.filter (fun j => ‖x I - x j‖ ≤ ‖x I - x L‖)).card : ℝ)
      - 600000 * ‖x I - x L‖ * ∑ j ∈ Finset.univ.filter (fun j => I ≠ j),
          (1 + ‖x I - x j‖) ^ (-3:ℝ)
      ≤ ∑ j, radT s (x I - x L) (x I - x j) := by
  have hlow := Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    radT_lower s hs hs1 (x I - x L) (x I - x j) hX hX4
  have eA : ∑ j, ((1 - s) * (2:ℝ) ^ (-s) * ‖x I - x L‖ ^ (1 - s) *
        (if ‖x I - x j‖ ≤ ‖x I - x L‖ then 1 else 0))
      = (1 - s) * (2:ℝ) ^ (-s) * ‖x I - x L‖ ^ (1 - s) *
        ((Finset.univ.filter (fun j => ‖x I - x j‖ ≤ ‖x I - x L‖)).card : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_boole]
  have eB : ∑ j, (600000 * ‖x I - x L‖ * (1 + ‖x I - x j‖) ^ (-3:ℝ) *
        (if x I - x j = 0 then 0 else 1))
      = 600000 * ‖x I - x L‖ * ∑ j ∈ Finset.univ.filter (fun j => I ≠ j),
          (1 + ‖x I - x j‖) ^ (-3:ℝ) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : I = j
    · subst hij
      simp
    · have hz : x I - x j ≠ 0 := norm_pos_iff.1 (hd j hij)
      simp [hz, hij]
  rw [Finset.sum_sub_distrib, eA, eB] at hlow
  exact hlow

theorem radial_core (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (full : FullStress p a) (hfull : full.Valid p a) (H s τ : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (hτ : τ ∈ Ioo 0 (H*s)) (i l : Fin n) (hil : i ≠ l)
    (hr : scaledR a H τ i l ≤ 1/4) :
    deriv (deriv (fun u => scaledR a H u i l)) τ ≥
      (1 - p.sigma) * (2:ℝ) ^ (-p.sigma) * ell p H *
        ((Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card : ℝ) *
        (scaledR a H τ i l) ^ (1 - p.sigma) -
      600000 * ell p H * prefixFullM p a full H s τ i * scaledR a H τ i l := by
  obtain ⟨-, -, -, -, -, hσ, hσ1, hlam, -⟩ := ha.valid
  obtain ⟨jj, hHj, hH1, -⟩ := hH
  have hH0 : 0 < H := by linarith
  have hτ' : τ ∈ Icc 0 (H*s) := Ioo_subset_Icc_self hτ
  set t0 := τ / H with ht0def
  have hτH : H * t0 = τ := by rw [ht0def]; field_simp
  have hts : t0 < s := by
    rw [ht0def, div_lt_iff₀ hH0]; linarith [hτ.2, mul_comm H s]
  have ht0 : t0 ∈ Ioo 0 p.T := ⟨div_pos hτ.1 hH0, lt_of_lt_of_le hts hs.2⟩
  have ht0I : t0 ∈ Icc 0 p.T := Ioo_subset_Icc_self ht0
  have hxa : ∀ t ∈ Icc 0 p.T, ∀ k, a.x t k = full.paths.x t (full.embed k) :=
    fun t ht k => ((hfull.2 t ht).2.2 k).1
  have hfx : ∀ k, ContinuousOn (fun t => full.paths.x t k) (Icc 0 p.T) := fun k => (hfull.1 k).1
  have hdist : ∀ t ∈ Icc 0 p.T, ∀ k m, k ≠ m → 0 < relR full.paths t k m :=
    fun t ht => (hfull.2 t ht).1
  have hf : ∀ t ∈ Icc 0 p.T, ∀ k, full.paths.f t k = 0 :=
    fun t ht k => ((hfull.2 t ht).2.1 k).1
  have hW : ∀ t ∈ Icc 0 p.T, ∀ k,
      HasDerivWithinAt (fun u => full.paths.x u k) (full.paths.v t k) (Icc 0 p.T) t :=
    fun t ht k => ((hfull.2 t ht).2.1 k).2.1
  have hv : ∀ t ∈ Icc 0 p.T, ∀ k,
      full.paths.v t k = full.paths.v 0 k + ∫ u in Icc 0 t, dimAccel p full.paths u k :=
    fun t ht k => ((hfull.2 t ht).2.1 k).2.2
  have hIL : full.embed i ≠ full.embed l := fun h => hil (full.embed.injective h)
  obtain ⟨hρ, K, hK, hKle⟩ := pair_second p hσ full.paths (full.embed i) (full.embed l) hIL t0 ht0
    hf hfx hdist hv hW
  have hscale : deriv (deriv (fun u => ‖full.paths.x (u/H) (full.embed i)
      - full.paths.x (u/H) (full.embed l)‖)) τ = K / H^2 := by
    have := scale_second_deriv (ρ := fun t => ‖full.paths.x t (full.embed i)
        - full.paths.x t (full.embed l)‖)
      (ρ1 := fun t => inner ℝ (full.paths.x t (full.embed i) - full.paths.x t (full.embed l))
        (full.paths.v t (full.embed i) - full.paths.v t (full.embed l))
        / ‖full.paths.x t (full.embed i) - full.paths.x t (full.embed l)‖)
      (K := K) (H := H) (t0 := t0) hH0.ne' hρ hK
    rw [hτH] at this
    exact this
  have hev : (fun u => scaledR a H u i l) =ᶠ[nhds τ] (fun u => ‖full.paths.x (u/H) (full.embed i)
      - full.paths.x (u/H) (full.embed l)‖) := by
    have hT' : Filter.Tendsto (fun u : ℝ => u / H) (nhds τ) (nhds t0) :=
      (continuous_id.div_const H).tendsto τ
    filter_upwards [hT'.eventually (Ioo_mem_nhds ht0.1 ht0.2)] with u hu
    have hu' : u / H ∈ Icc 0 p.T := Ioo_subset_Icc_self hu
    simp only [scaledR, relR, relX]
    rw [hxa _ hu' i, hxa _ hu' l]
  have hd2 : deriv (deriv (fun u => scaledR a H u i l)) τ
      = deriv (deriv (fun u => ‖full.paths.x (u/H) (full.embed i)
      - full.paths.x (u/H) (full.embed l)‖)) τ := (hev.deriv).deriv_eq
  have hXr : scaledR a H τ i l = ‖full.paths.x t0 (full.embed i)
      - full.paths.x t0 (full.embed l)‖ := by
    simp only [scaledR, relR, relX]
    rw [hxa _ ht0I i, hxa _ ht0I l]
  have hX0pos : 0 < ‖full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed l)‖ :=
    hdist t0 ht0I _ _ hIL
  have hX14 : ‖full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed l)‖ ≤ 1/4 := by
    rw [← hXr]; exact hr
  have hS := radial_sum_lower p.sigma hσ hσ1 (fun k => full.paths.x t0 k) (full.embed i)
    (full.embed l) hX0pos hX14 (fun j hj => hdist t0 ht0I _ _ hj)
  beta_reduce at hS
  rw [← hXr] at hS
  have e1 : ∀ j, scaledR a H τ i j = ‖full.paths.x t0 (full.embed i)
      - full.paths.x t0 (full.embed j)‖ := fun j => by
    simp only [scaledR, relR, relX]
    rw [hxa _ ht0I i, hxa _ ht0I j]
  have hcard : (Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card
      ≤ (Finset.univ.filter (fun j : Fin p.N => ‖full.paths.x t0 (full.embed i)
          - full.paths.x t0 j‖ ≤ scaledR a H τ i l)).card := by
    apply Finset.card_le_card_of_injOn full.embed
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [← e1 j]
      exact hj.2
    · intro j1 _ j2 _ h
      exact full.embed.injective h
  have hN : ((Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card : ℝ)
      ≤ ((Finset.univ.filter (fun j : Fin p.N => ‖full.paths.x t0 (full.embed i)
          - full.paths.x t0 j‖ ≤ scaledR a H τ i l)).card : ℝ) := by
    exact_mod_cast hcard
  have hLC : prefixFullM p a full H s τ i = ∑ j ∈ Finset.univ.filter (fun j => full.embed i ≠ j),
      (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 j‖) ^ (-3:ℝ) := by
    simp only [prefixFullM, localCountM, scaledR, relR, relX, if_pos hτ']
    rfl
  have hcpos : 0 ≤ (1 - p.sigma) * (2:ℝ) ^ (-p.sigma) * scaledR a H τ i l ^ (1 - p.sigma) :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _))
      (Real.rpow_nonneg (by rw [hXr]; exact norm_nonneg _) _)
  have hmono := mul_le_mul_of_nonneg_left hN hcpos
  have hSlow : (1 - p.sigma) * (2:ℝ) ^ (-p.sigma) * scaledR a H τ i l ^ (1 - p.sigma) *
      ((Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card : ℝ)
      - 600000 * scaledR a H τ i l * ∑ j ∈ Finset.univ.filter (fun j => full.embed i ≠ j),
          (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 j‖) ^ (-3:ℝ)
      ≤ ∑ j, radT p.sigma (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed l))
          (full.paths.x t0 (full.embed i) - full.paths.x t0 j) := by
    linarith [hmono, hS]
  have hpos : 0 ≤ ell p H := by
    unfold ell
    exact div_nonneg hlam.le (sq_nonneg _)
  have hfinal := mul_le_mul_of_nonneg_left hSlow hpos
  have hchain : ell p H * ∑ j, radT p.sigma (full.paths.x t0 (full.embed i)
      - full.paths.x t0 (full.embed l)) (full.paths.x t0 (full.embed i) - full.paths.x t0 j)
      ≤ K / H^2 := by
    unfold ell
    rw [div_mul_eq_mul_div]
    gcongr
  have expand : (1 - p.sigma) * (2:ℝ) ^ (-p.sigma) * ell p H *
      ((Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card : ℝ) *
      (scaledR a H τ i l) ^ (1 - p.sigma) -
      600000 * ell p H * (∑ j ∈ Finset.univ.filter (fun j => full.embed i ≠ j),
          (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 j‖) ^ (-3:ℝ)) *
        scaledR a H τ i l
      = ell p H * ((1 - p.sigma) * (2:ℝ) ^ (-p.sigma) * scaledR a H τ i l ^ (1 - p.sigma) *
      ((Finset.univ.filter (fun j => j ≠ i ∧ scaledR a H τ i j ≤ scaledR a H τ i l)).card : ℝ)
      - 600000 * scaledR a H τ i l * ∑ j ∈ Finset.univ.filter (fun j => full.embed i ≠ j),
          (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 j‖) ^ (-3:ℝ)) := by
    ring
  rw [hd2, hscale, hLC, ge_iff_le, expand]
  linarith [hfinal, hchain]

end RepulsiveChaos
