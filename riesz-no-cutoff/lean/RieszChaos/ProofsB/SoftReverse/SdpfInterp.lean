module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # P7 of `sdpr_hR`: a bounded function with Lipschitz gradient has a small gradient (prefix `sdpf_`)

If `|u| ≤ A` on a real inner product space, `∇u` is `L`-Lipschitz, then `‖∇u(v)‖ ≤ 4 √(A L)`.
Proof: along the unit direction `e = ∇u(v)/‖∇u(v)‖` at the step `r = √(A/L)`, the function
`χ(τ) = u(v+τe) - u(v) - τ g + L τ²/2` (with `g = ‖∇u(v)‖`) is monotone on `[0,∞)`, so
`r g ≤ 2A + L r²/2 = 5A/2`, and `r √(AL) = A`. -/

@[expose] public section

open Set

namespace RieszChaos.ProofsB

/-- The one-dimensional interpolation estimate along the gradient direction. -/
lemma sdpf_grad_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : E → ℝ) (G : E → E) (hu : ∀ w, HasGradientAt u (G w) w) (v e : E) (L : ℝ)
    (he : ‖e‖ = 1) (hGL : ∀ w w' : E, ‖G w - G w'‖ ≤ L * ‖w - w'‖) :
    ∀ r : ℝ, 0 ≤ r →
      r * inner ℝ (G v) e ≤ (u (v + r • e) - u v) + L * r ^ 2 / 2 := by
  intro r hr
  set g : ℝ := inner ℝ (G v) e with hg
  have hline : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => v + τ • e) e τ := fun τ => by
    simpa using ((hasDerivAt_id τ).smul_const e).const_add v
  have hφ : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => u (v + τ • e)) (inner ℝ (G (v + τ • e)) e) τ := by
    intro τ
    have h := HasFDerivAt.comp_hasDerivAt τ (hu (v + τ • e)).hasFDerivAt (hline τ)
    rw [InnerProductSpace.toDual_apply_apply] at h
    exact h
  let χ : ℝ → ℝ := fun τ => u (v + τ • e) - u v - τ * g + L * τ ^ 2 / 2
  have hχ : ∀ τ : ℝ, HasDerivAt χ (inner ℝ (G (v + τ • e)) e - g + L * τ) τ := by
    intro τ
    have h2 : HasDerivAt (fun τ : ℝ => τ * g) g τ := by
      simpa using (hasDerivAt_id τ).mul_const g
    have h3 : HasDerivAt (fun τ : ℝ => L * τ ^ 2 / 2) (L * τ) τ := by
      have := ((hasDerivAt_pow 2 τ).const_mul L).div_const 2
      convert this using 1
      norm_num <;> ring
    have := ((hφ τ).sub_const (u v)).sub h2 |>.add h3
    convert this using 1 <;> ring
  have hnn : ∀ τ : ℝ, 0 ≤ τ → 0 ≤ inner ℝ (G (v + τ • e)) e - g + L * τ := by
    intro τ hτ
    have hdiff : ‖(v + τ • e) - v‖ = τ := by
      rw [add_sub_cancel_left, norm_smul, he, Real.norm_eq_abs, mul_one, abs_of_nonneg hτ]
    have hb : |inner ℝ (G (v + τ • e) - G v) e| ≤ L * τ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [he, mul_one]
      have := hGL (v + τ • e) v
      rw [hdiff] at this
      exact this
    rw [inner_sub_left] at hb
    have := (abs_le.mp hb).1
    linarith
  have hmono : MonotoneOn χ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun τ _ => (hχ τ).continuousAt.continuousWithinAt)
      (fun τ _ => (hχ τ).differentiableAt.differentiableWithinAt) ?_
    intro τ hτ
    rw [interior_Ici] at hτ
    rw [(hχ τ).deriv]
    exact hnn τ (le_of_lt hτ)
  have h0 : χ 0 ≤ χ r := hmono (show (0:ℝ) ∈ Ici (0:ℝ) from le_refl _) (Set.mem_Ici.mpr hr) hr
  simp only [χ, zero_smul, add_zero, zero_mul, sub_self, zero_pow two_ne_zero,
    zero_div, mul_zero, add_zero] at h0
  linarith

/-- **P7.** `‖∇u(v)‖ ≤ 4 √(A L)` for `|u| ≤ A` and `L`-Lipschitz gradient. -/
theorem sdpf_interp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : E → ℝ} {G : E → E} (hu : ∀ w, HasGradientAt u (G w) w) {A L : ℝ}
    (hA : 0 < A) (hL : 0 < L) (hbd : ∀ w, |u w| ≤ A)
    (hGL : ∀ w w' : E, ‖G w - G w'‖ ≤ L * ‖w - w'‖) (v : E) :
    ‖G v‖ ≤ 4 * Real.sqrt (A * L) := by
  rcases eq_or_ne (G v) 0 with h0 | hne
  · rw [h0, norm_zero]; positivity
  set n : ℝ := ‖G v‖ with hn
  have hnpos : 0 < n := norm_pos_iff.mpr hne
  set e : E := n⁻¹ • G v with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnpos), ← hn,
      inv_mul_cancel₀ hnpos.ne']
  have hg : inner ℝ (G v) e = n := by
    rw [he_def, inner_smul_right, real_inner_self_eq_norm_sq, ← hn]
    field_simp
  set r : ℝ := Real.sqrt (A / L) with hr_def
  have hrpos : 0 < r := Real.sqrt_pos.mpr (div_pos hA hL)
  have hline := sdpf_grad_line u G hu v e L he hGL r hrpos.le
  rw [hg] at hline
  have hbdr1 := hbd (v + r • e)
  have hbdr0 := hbd v
  have hr2 : L * r ^ 2 / 2 = A / 2 := by
    rw [hr_def, Real.sq_sqrt (div_nonneg hA.le hL.le)]
    field_simp
  have hrs : r * Real.sqrt (A * L) = A := by
    rw [hr_def, ← Real.sqrt_mul (div_nonneg hA.le hL.le)]
    rw [show A / L * (A * L) = A ^ 2 by field_simp]
    exact Real.sqrt_sq hA.le
  have hbound : r * n ≤ r * (4 * Real.sqrt (A * L)) := by
    have h1 : (u (v + r • e) - u v) ≤ 2 * A := by
      have := (abs_le.mp hbdr1).2
      have := (abs_le.mp hbdr0).1
      linarith
    have h2 : r * n ≤ 5 * A / 2 := by linarith
    nlinarith
  exact le_of_mul_le_mul_left hbound hrpos

end RieszChaos.ProofsB
