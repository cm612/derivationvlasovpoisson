module
public import ThermalChaos.Infra.OneSidedDefs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- OA helper: `√(1+x²)²= 1+x²`. -/
theorem oa_sqrt_sq (x : ℝ) : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- OA helper: `1 ≤ √(1+x²)`. -/
theorem oa_sqrt_ge_one (x : ℝ) : 1 ≤ Real.sqrt (1 + x ^ 2) := by
  nlinarith [Real.sqrt_nonneg (1 + x ^ 2), oa_sqrt_sq x, sq_nonneg x]

/-- OA helper: `√(1+x²) ≤ 1+|x|`. -/
theorem oa_sqrt_le (x : ℝ) : Real.sqrt (1 + x ^ 2) ≤ 1 + |x| := by
  nlinarith [Real.sqrt_nonneg (1 + x ^ 2), oa_sqrt_sq x, sq_abs x, abs_nonneg x]

/-- OA1. Rationalisation `psi x = x²/(√(1+x²)+1)` (`√(1+x²) ≤ 1 + |x|` gives `psi x ≥ x²/(|x|+2)`; `√(1+x²) ≥ 1` gives `psi ≤ x²/2`;
`x² = (√(1+x²)−1)(√(1+x²)+1)`).  15 lines. -/
theorem oa_psi_rational (x : ℝ) : psi x = x ^ 2 / (Real.sqrt (1 + x ^ 2) + 1) ∧ x ^ 2 / (|x| + 2) ≤ psi x := by
  have hs := oa_sqrt_sq x
  have hsu := oa_sqrt_le x
  have hpos : (0 : ℝ) < Real.sqrt (1 + x ^ 2) + 1 := by positivity
  have hpsi : psi x = x ^ 2 / (Real.sqrt (1 + x ^ 2) + 1) := by
    unfold psi
    rw [eq_div_iff hpos.ne']
    linear_combination hs
  refine ⟨hpsi, ?_⟩
  rw [hpsi]
  exact div_le_div_of_nonneg_left (sq_nonneg x) hpos (by linarith)

/-- OA2. `0 ≤ psi ≤ |x|`, `psi ≤ x²/2`.  15 lines. -/
theorem oa_psi_basic (x : ℝ) : 0 ≤ psi x ∧ psi x ≤ |x| ∧ psi x ≤ x ^ 2 / 2 := by
  have hs1 := oa_sqrt_ge_one x
  have hsu := oa_sqrt_le x
  have hpsi := (oa_psi_rational x).1
  refine ⟨?_, ?_, ?_⟩
  · unfold psi; linarith
  · unfold psi; linarith
  · rw [hpsi]
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by linarith)

/-- OA helper: linear lower bound `|x|/3 ≤ psi x` for `|x| ≥ 1`. -/
theorem oa_psi_lower_linear (x : ℝ) (h : 1 ≤ |x|) : |x| / 3 ≤ psi x := by
  refine le_trans ?_ (oa_psi_rational x).2
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h)]

/-- OA helper: quadratic lower bound `x²/3 ≤ psi x` for `|x| ≤ 1`. -/
theorem oa_psi_lower_quad (x : ℝ) (h : |x| ≤ 1) : x ^ 2 / 3 ≤ psi x := by
  refine le_trans ?_ (oa_psi_rational x).2
  exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith [abs_nonneg x])

/-- OA3. Smooth, convex (`psi x = ‖(1,x)‖ − 1` is a norm composed with an affine map in the Euclidean `ℝ²`: `convexOn_univ_norm`,
`ConvexOn.comp_affineMap`; or second derivative `(1+x²)^{-3/2} > 0`), `deriv psi x = x/√(1+x²)` (`|·| < 1`).  25 lines. -/
theorem oa_psi_smooth_convex :
    ConvexOn ℝ univ psi ∧ ContDiff ℝ (⊤ : ℕ∞) psi ∧ ∀ x, deriv psi x = x / Real.sqrt (1 + x ^ 2) := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    intro x
    have := (hasDerivAt_pow 2 x).const_add 1
    convert this using 1
    norm_num
  have hderiv : ∀ x : ℝ, HasDerivAt psi (x / Real.sqrt (1 + x ^ 2)) x := by
    intro x
    have hpos : (0 : ℝ) < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h2 := (HasDerivAt.sqrt (hd1 x) (by positivity)).sub_const 1
    show HasDerivAt (fun y => Real.sqrt (1 + y ^ 2) - 1) _ x
    convert h2 using 1
    field_simp
  have hsm : ContDiff ℝ (⊤ : ℕ∞) psi := by
    have e : psi = fun y : ℝ => Real.sqrt (1 + y ^ 2) - 1 := rfl
    have hc : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => 1 + y ^ 2) := contDiff_const.add (contDiff_id.pow 2)
    have hq : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => Real.sqrt (1 + y ^ 2)) :=
      ContDiff.sqrt hc (fun y => by show (1 : ℝ) + y ^ 2 ≠ 0; positivity)
    rw [e]
    exact hq.sub contDiff_const
  have hd2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => y / Real.sqrt (1 + y ^ 2))
      (1 / (Real.sqrt (1 + x ^ 2) * (1 + x ^ 2))) x := by
    intro x
    have hpos : (0 : ℝ) < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h2 := HasDerivAt.sqrt (hd1 x) (by positivity)
    have h3 := (hasDerivAt_id x).div h2 hpos.ne'
    convert h3 using 1
    · funext y; simp
    · simp only [id]
      have hs := oa_sqrt_sq x
      generalize Real.sqrt (1 + x ^ 2) = s at hs hpos ⊢
      rw [← hs]
      field_simp
      linarith [hs]
  have hconv : ConvexOn ℝ univ psi := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => x / Real.sqrt (1 + x ^ 2))
      (f'' := fun x => 1 / (Real.sqrt (1 + x ^ 2) * (1 + x ^ 2)))
      convex_univ hsm.continuous.continuousOn ?_ ?_ ?_
    · intro x _
      rw [interior_univ]
      exact (hderiv x).hasDerivWithinAt
    · intro x _
      rw [interior_univ]
      exact (hd2 x).hasDerivWithinAt
    · intro x _
      positivity
  exact ⟨hconv, hsm, fun x => (hderiv x).deriv⟩

/-- OA4. `(1+|x|)(psi')² ≤ 6 psi`: with `|psi'|² = x²/(1+x²)` and `psi = x²/(√(1+x²)+1)` it is
`(1+|x|)(√(1+x²)+1) ≤ 6(1+x²)`; `|x| ≤ 1`: `≤ 2(√2+1) < 5 ≤ 6`; `|x| ≥ 1`: `1+|x| ≤ 2|x|`, `√(1+x²)+1 ≤ 3|x|`, product `≤ 6x² ≤ 6(1+x²)`.
`x = 0`: both sides `0`.  25 lines. -/
theorem oa_psi_deriv_sq (x : ℝ) : (1 + |x|) * |deriv psi x| ^ 2 ≤ 6 * psi x := by
  rw [oa_psi_smooth_convex.2.2 x, sq_abs, div_pow, oa_sqrt_sq x]
  have hpsi := (oa_psi_rational x).1
  have hsu := oa_sqrt_le x
  have hs0 := Real.sqrt_nonneg (1 + x ^ 2)
  have key : (1 + |x|) * (Real.sqrt (1 + x ^ 2) + 1) ≤ 6 * (1 + x ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hsu (by positivity : (0 : ℝ) ≤ 1 + |x|),
      sq_abs x, sq_nonneg (|x| - 3 / 10), abs_nonneg x]
  have e1 : (1 + |x|) * (x ^ 2 / (1 + x ^ 2)) = ((1 + |x|) * x ^ 2) / (1 + x ^ 2) := by ring
  have e2 : 6 * (x ^ 2 / (Real.sqrt (1 + x ^ 2) + 1)) = (6 * x ^ 2) / (Real.sqrt (1 + x ^ 2) + 1) := by ring
  rw [hpsi, e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg x)]

/-- OA5. `e^x ≤ 1 + x + 4 e^Λ psi x` for `x ≤ Λ` (`Λ ≥ 1`), `0 ≤ 1 + x + 4 e^Λ psi x` otherwise needs `x > Λ`: the left side is `0` and the
right side is `1 + x + … ≥ 1 + Λ + … > 0`; hidden: for `x ≤ -1` the right side `≥ 1 + x + (4/3)... |x| ≥ 1 > e^x` since `psi x ≥ |x|/3` (`|x| ≥ 1`, OA1).
Cases: `|x| ≤ 1`: `e^x ≤ 1 + x + (e/2)x²` and `psi ≥ x²/3`, `4e^Λ/3 ≥ e/2`; `1 ≤ x ≤ Λ`: `e^x ≤ e^Λ ≤ 4e^Λ psi`; `x < −1`: `e^x < 1`, `1 + x + A psi ≥ 1 + x + (A/3)|x| ≥ 1`.  30 lines. -/
theorem oa_psi_exp (Λ : ℝ) (hΛ : 1 ≤ Λ) (x : ℝ) :
    (if x ≤ Λ then Real.exp x else 0) ≤ 1 + x + (4 * Real.exp Λ) * psi x := by
  have hA : 4 ≤ 4 * Real.exp Λ := by
    have := Real.one_le_exp (show (0 : ℝ) ≤ Λ by linarith)
    linarith
  have hp0 := (oa_psi_basic x).1
  have hAp : 4 * psi x ≤ 4 * Real.exp Λ * psi x := mul_le_mul_of_nonneg_right hA hp0
  by_cases hxΛ : x ≤ Λ
  · simp only [hxΛ, ite_true]
    rcases le_total x (-1) with h1 | h1
    · have hx : |x| = -x := abs_of_nonpos (by linarith)
      have hl := oa_psi_lower_linear x (by rw [hx]; linarith)
      have hexp : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [hx] at hl
      linarith
    · rcases le_total x 1 with h2 | h2
      · have hab : |x| ≤ 1 := abs_le.mpr ⟨by linarith, h2⟩
        have hq := oa_psi_lower_quad x hab
        have hT := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hab)).2
        nlinarith [sq_nonneg x]
      · have hx1 : 1 ≤ |x| := by rw [abs_of_nonneg (by linarith)]; exact h2
        have hl := oa_psi_lower_linear x hx1
        rw [abs_of_nonneg (by linarith)] at hl
        have hpsi1 : (1 : ℝ) / 4 ≤ psi x := by linarith
        have hexp : Real.exp x ≤ Real.exp Λ := Real.exp_le_exp.mpr hxΛ
        have hm := mul_le_mul_of_nonneg_left hpsi1 (Real.exp_nonneg Λ)
        linarith
  · simp only [hxΛ, ite_false]
    have : 0 ≤ 4 * Real.exp Λ * psi x := mul_nonneg (by positivity) hp0
    linarith

/-- OA-theorem `psi_facts_proof`: the frozen conclusion of `psi_facts` assembled from OA1-OA5. -/
theorem psi_facts_proof (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ConvexOn ℝ univ psi ∧ ContDiff ℝ (⊤ : ℕ∞) psi ∧
    (∀ x, 0 ≤ psi x ∧ psi x ≤ |x| ∧ psi x ≤ x^2/2) ∧
    (∀ x, (1+|x|)*|deriv psi x|^2 ≤ 6*psi x) ∧
    ∀ x, (if x ≤ Λ then Real.exp x else 0) ≤
      1+x+(4*Real.exp Λ)*psi x := by
  obtain ⟨hconv, hsm, hd⟩ := oa_psi_smooth_convex
  exact ⟨hconv, hsm, oa_psi_basic, oa_psi_deriv_sq, oa_psi_exp Λ hΛ⟩

end ThermalChaos.OneSidedProofs
