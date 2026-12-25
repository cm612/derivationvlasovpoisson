module

public import RepulsiveChaos.Setting.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Radial force profiles (G1)

A radial profile `g` describes the dimensionless pair force `lam * g(r)` of the stress layer.
Part D uses `g = min (r^(1-sigma)) (r^(-2))`; Part F uses the cut-off profile
`zeta r^(1-sigma) + (1-zeta) r^(-2)`.  Nothing in this file depends on either of them. -/

@[expose] public section
namespace RepulsiveChaos
open Set

/-- The radial field `x ↦ g(|x|) x/|x|` (value `0` at the origin). -/
noncomputable def profField (g : ℝ → ℝ) (x : Pos) : Pos := (g ‖x‖ / ‖x‖) • x

/-- The contracts of a radial profile `g` of exponent `sigma` with constant `Cg`. -/
structure IsRadialProfile (sigma Cg : ℝ) (g : ℝ → ℝ) : Prop where
  /-- (a) positivity -/
  pos : ∀ r : ℝ, 0 < r → 0 < g r
  /-- (a) continuity on `(0,∞)` -/
  cont : ContinuousOn g (Ioi 0)
  /-- (b) comparability with the envelope, upper -/
  le_env : ∀ r : ℝ, 0 < r → g r ≤ Cg * min (r ^ (1 - sigma)) (r ^ (-2 : ℝ))
  /-- (b) comparability with the envelope, lower -/
  env_le : ∀ r : ℝ, 0 < r → Cg⁻¹ * min (r ^ (1 - sigma)) (r ^ (-2 : ℝ)) ≤ g r
  /-- (c) exact power near the origin -/
  inner : ∀ r : ℝ, 0 < r → r ≤ 3 / 4 → g r = r ^ (1 - sigma)
  /-- (c) exact Coulomb force outside the unit ball -/
  outer : ∀ r : ℝ, 1 ≤ r → g r = r ^ (-2 : ℝ)
  /-- (d) Lipschitz bound of the radial field on the annulus `1/4 ≤ |x| ≤ 5` -/
  lip_ann : ∀ x y : Pos, 1 / 4 ≤ ‖x‖ → ‖x‖ ≤ 5 → 1 / 4 ≤ ‖y‖ → ‖y‖ ≤ 5 →
    ‖profField g x - profField g y‖ ≤ Cg * ‖x - y‖
  /-- (d) decay of the Lipschitz constant far away -/
  lip_far : ∀ m : ℝ, 1 ≤ m → ∀ x y : Pos, m ≤ ‖x‖ → m ≤ ‖y‖ → ‖x - y‖ ≤ 1 / 2 →
    ‖profField g x - profField g y‖ ≤ Cg * m ^ (-3 : ℝ) * ‖x - y‖

/-- A radial profile of exponent `sigma` (PLAN section 11, G1), as a bundled record. -/
structure RadialProfile (sigma : ℝ) where
  g : ℝ → ℝ
  Cg : ℝ
  one_le_Cg : 1 ≤ Cg
  spec : IsRadialProfile sigma Cg g

/-- A family of radial profiles, one for each exponent `0 < sigma < 1`, with a common constant.
Part D: `minFamily`; Part F: the cut-off family built from `zeta`. -/
class ProfileFamily where
  g : ℕ → ℝ → ℝ → ℝ
  Cg : ℝ
  one_le : 1 ≤ Cg
  spec : ∀ (ν : ℕ) (σ : ℝ), 0 < σ → σ < 1 → IsRadialProfile σ Cg (g ν σ)
  /-- nonnegativity on `[0,∞)` for every exponent (so that the hypothesis-free lemmas on `dimForce` survive) -/
  nonneg : ∀ (ν : ℕ) (σ r : ℝ), 0 ≤ r → 0 ≤ g ν σ r
  /-- the profile vanishes at the origin (for `σ ≠ 1`) -/
  zero : ∀ (ν : ℕ) (σ : ℝ), σ ≠ 1 → g ν σ 0 = 0
  /-- continuity on `(0,∞)` for every exponent -/
  cont : ∀ (ν : ℕ) (σ : ℝ), ContinuousOn (g ν σ) (Ioi 0)

/-- The envelope profile `min (r^(1-sigma)) (r^(-2))`. -/
noncomputable def minG (σ r : ℝ) : ℝ := min (r ^ (1 - σ)) (r ^ (-2 : ℝ))

/-! ## Scalar facts -/

/-- Lipschitz bound for `rpow` on `[m, ∞)`, nonpositive exponent. -/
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

/-- Lipschitz bound for `rpow` with exponent in `[0,1]` on `[m, ∞)`. -/
theorem rpow_diff_le_pos (α m p q : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1) (hm : 0 < m) (hmp : m ≤ p)
    (hpq : p ≤ q) : |p ^ α - q ^ α| ≤ α * m ^ (α - 1) * (q - p) := by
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
  have hmξ : ξ ^ (α - 1) ≤ m ^ (α - 1) :=
    Real.rpow_le_rpow_of_nonpos hm (by linarith [hξ.1, hmp]) (by linarith)
  have hsl : q ^ α - p ^ α = α * ξ ^ (α - 1) * (q - p) := by
    have hne : q - p ≠ 0 := by linarith
    field_simp at hξeq
    linarith [hξeq]
  have hB : 0 ≤ ξ ^ (α - 1) := Real.rpow_nonneg hξpos.le _
  have hqp : 0 ≤ q - p := by linarith
  have habs : |α * ξ ^ (α - 1) * (q - p)| = α * ξ ^ (α - 1) * (q - p) :=
    abs_of_nonneg (mul_nonneg (mul_nonneg hα hB) hqp)
  rw [abs_sub_comm, hsl, habs]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmξ hα) hqp

theorem rpow_neg_natish (b : ℝ) (hb : 0 < b) (k : ℕ) : b ^ (-(k : ℝ)) = ((b ^ k))⁻¹ := by
  rw [Real.rpow_neg hb.le, Real.rpow_natCast]

/-- `r^(-2) / r = r^(-3)`. -/
theorem rpow_neg_two_div (r : ℝ) (hr : 0 < r) : r ^ (-2 : ℝ) / r = r ^ (-3 : ℝ) := by
  rw [show (-3 : ℝ) = -2 + -1 by norm_num, Real.rpow_add hr, Real.rpow_neg_one]
  field_simp

/-- `r^(1-σ) / r = r^(-σ)`. -/
theorem rpow_one_sub_div (σ r : ℝ) (hr : 0 < r) : r ^ (1 - σ) / r = r ^ (-σ) := by
  rw [show 1 - σ = 1 + -σ by ring, Real.rpow_add hr, Real.rpow_one]
  field_simp

/-! ## From scalar bounds to the Lipschitz contracts of the radial field -/

theorem profField_sub_norm (g : ℝ → ℝ) (x y : Pos) :
    ‖profField g x - profField g y‖ ≤
      |g ‖x‖ / ‖x‖| * ‖x - y‖ + |g ‖x‖ / ‖x‖ - g ‖y‖ / ‖y‖| * ‖y‖ := by
  have e : profField g x - profField g y =
      (g ‖x‖ / ‖x‖) • (x - y) + (g ‖x‖ / ‖x‖ - g ‖y‖ / ‖y‖) • y := by
    unfold profField
    simp only [smul_sub, sub_smul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Annulus Lipschitz bound from scalar bounds on `h = g/r`. -/
theorem profField_lip_ann_of (g : ℝ → ℝ) (L M : ℝ)
    (hM : ∀ p : ℝ, 1 / 4 ≤ p → p ≤ 5 → 0 ≤ g p / p ∧ g p / p ≤ M)
    (hL : ∀ p q : ℝ, 1 / 4 ≤ p → p ≤ 5 → 1 / 4 ≤ q → q ≤ 5 → p ≤ q →
      |g p / p - g q / q| ≤ L * (q - p))
    (x y : Pos) (hx1 : 1 / 4 ≤ ‖x‖) (hx2 : ‖x‖ ≤ 5) (hy1 : 1 / 4 ≤ ‖y‖) (hy2 : ‖y‖ ≤ 5) :
    ‖profField g x - profField g y‖ ≤ (M + 5 * L) * ‖x - y‖ := by
  refine (profField_sub_norm g x y).trans ?_
  have hA : |g ‖x‖ / ‖x‖| ≤ M := by
    obtain ⟨h0, h1⟩ := hM ‖x‖ hx1 hx2
    rw [abs_of_nonneg h0]; exact h1
  have hL0 : 0 ≤ L := by
    have := hL (1 / 4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 := abs_nonneg (g (1 / 4) / (1 / 4) - g 1 / 1)
    nlinarith
  have hB : |g ‖x‖ / ‖x‖ - g ‖y‖ / ‖y‖| ≤ L * ‖x - y‖ := by
    rcases le_total ‖x‖ ‖y‖ with h | h
    · have := hL ‖x‖ ‖y‖ hx1 hx2 hy1 hy2 h
      have h2 : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
        linarith [abs_norm_sub_norm_le x y, neg_abs_le (‖x‖ - ‖y‖)]
      linarith [mul_le_mul_of_nonneg_left h2 hL0]
    · have := hL ‖y‖ ‖x‖ hy1 hy2 hx1 hx2 h
      have h2 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := by
        linarith [abs_norm_sub_norm_le x y, le_abs_self (‖x‖ - ‖y‖)]
      rw [abs_sub_comm]
      linarith [mul_le_mul_of_nonneg_left h2 hL0]
  have hD := norm_nonneg (x - y)
  have hYn := norm_nonneg y
  nlinarith [mul_le_mul_of_nonneg_right hA hD, mul_le_mul_of_nonneg_left hB hYn,
    mul_le_mul_of_nonneg_left hy2 (mul_nonneg hL0 hD)]

theorem profField_lip_far_core (g : ℝ → ℝ) (hout : ∀ r : ℝ, 1 ≤ r → g r = r ^ (-2 : ℝ))
    (m : ℝ) (hm1 : 1 ≤ m) (x y : Pos)
    (hxy : ‖x‖ ≤ ‖y‖) (hmx : m ≤ ‖x‖) (hd : ‖x - y‖ ≤ 1 / 2) :
    ‖profField g x - profField g y‖ ≤ 6 * m ^ (-3 : ℝ) * ‖x - y‖ := by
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
  have hx' : g p / p = p ^ (-3 : ℝ) := by
    rw [hout p hp1]; exact rpow_neg_two_div p hp0
  have hy' : g q / q = q ^ (-3 : ℝ) := by
    rw [hout q (by linarith)]; exact rpow_neg_two_div q (by linarith)
  have hl := rpow_diff_le (-3) p p q (by norm_num) hp0 le_rfl hxy
  have e : -(-3 : ℝ) * p ^ ((-3 : ℝ) - 1) = 3 * p ^ (-4 : ℝ) := by norm_num
  rw [e] at hl
  have hA : p ^ (-3 : ℝ) = p ^ (-4 : ℝ) * p := by
    rw [show (-3 : ℝ) = -4 + 1 by norm_num, Real.rpow_add hp0, Real.rpow_one]
  have hpD : p ^ (-3 : ℝ) ≤ m ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hm0 hmx (by norm_num)
  have hP4 : 0 ≤ p ^ (-4 : ℝ) := Real.rpow_nonneg hp0.le _
  have hD : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hB : 0 ≤ m ^ (-3 : ℝ) := Real.rpow_nonneg hm0.le _
  have hA0 : 0 ≤ p ^ (-3 : ℝ) := Real.rpow_nonneg hp0.le _
  have hrad : ‖profField g x - profField g y‖ ≤
      |g p / p| * ‖x - y‖ + |g p / p - g q / q| * q :=
    profField_sub_norm g x y
  rw [hx', hy', abs_of_nonneg hA0] at hrad
  have hl' : |p ^ (-3 : ℝ) - q ^ (-3 : ℝ)| ≤ 3 * p ^ (-4 : ℝ) * (q - p) := hl
  have t1 : p ^ (-3 : ℝ) * ‖x - y‖ ≤ m ^ (-3 : ℝ) * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right hpD hD
  have t2 : |p ^ (-3 : ℝ) - q ^ (-3 : ℝ)| * q ≤ 9 / 2 * m ^ (-3 : ℝ) * (q - p) := by
    have hq0 : 0 ≤ q := by linarith
    have s1 : |p ^ (-3 : ℝ) - q ^ (-3 : ℝ)| * q ≤ 3 * p ^ (-4 : ℝ) * (q - p) * q :=
      mul_le_mul_of_nonneg_right hl' hq0
    have s2 : 3 * p ^ (-4 : ℝ) * (q - p) * q ≤ 3 * p ^ (-4 : ℝ) * (q - p) * (3 / 2 * p) := by
      apply mul_le_mul_of_nonneg_left hq32
      exact mul_nonneg (mul_nonneg (by norm_num) hP4) hqp0
    have s3 : 3 * p ^ (-4 : ℝ) * (q - p) * (3 / 2 * p) = 9 / 2 * p ^ (-3 : ℝ) * (q - p) := by
      rw [hA]; ring
    have s4 : 9 / 2 * p ^ (-3 : ℝ) * (q - p) ≤ 9 / 2 * m ^ (-3 : ℝ) * (q - p) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpD (by norm_num)) hqp0
    linarith
  have t3 : 9 / 2 * m ^ (-3 : ℝ) * (q - p) ≤ 9 / 2 * m ^ (-3 : ℝ) * ‖x - y‖ :=
    mul_le_mul_of_nonneg_left hqp (by positivity)
  nlinarith [mul_nonneg hB hD]

/-- Far Lipschitz bound from the exact Coulomb force outside the unit ball. -/
theorem profField_lip_far (g : ℝ → ℝ) (hout : ∀ r : ℝ, 1 ≤ r → g r = r ^ (-2 : ℝ))
    (m : ℝ) (hm1 : 1 ≤ m) (x y : Pos) (hmx : m ≤ ‖x‖) (hmy : m ≤ ‖y‖) (hd : ‖x - y‖ ≤ 1 / 2) :
    ‖profField g x - profField g y‖ ≤ 6 * m ^ (-3 : ℝ) * ‖x - y‖ := by
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact profField_lip_far_core g hout m hm1 x y h hmx hd
  · have := profField_lip_far_core g hout m hm1 y x h hmy (by rw [norm_sub_rev]; exact hd)
    rw [norm_sub_rev (profField g x), norm_sub_rev x y]
    exact this

end RepulsiveChaos
