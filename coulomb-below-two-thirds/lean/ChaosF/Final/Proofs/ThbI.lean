module

public import ChaosF.Final.Proofs.ThbH

/-! # Thermal part, B4 (a1): Gaussian mixture representation of `W_r`.

`thb_W r z z' = (|x - x'|^2 + r^2)^{-1/2}` is a positive mixture of products of Gaussians:
`W_r(x - y) = int_{s>0} int_u w(s) g_s(x - u) g_s(y - u) du ds`, `g_s(v) = exp(-2 s |v|^2)`, `w >= 0`.
Ingredients: the Gaussian convolution identity (completing the square), and the Gamma integral
`A^{-1/2} = pi^{-1/2} int_{s>0} s^{-1/2} exp(-A s) ds`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

lemma thb_int_gauss {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Pos => Real.exp (-b * ‖v‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Pos) (b := (b : ℂ)) (by simpa using hb) 0 0
  refine (h.norm).congr (ae_of_all _ fun v => ?_)
  simp only [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

/-- Completing the square: `g_s(x-u) g_s(y-u) = exp(-s|x-y|^2) g'_s(u - (x+y)/2)`. -/
lemma thb_gg_pt {s : ℝ} (x y u : Pos) :
    Real.exp (-(2 * s) * ‖x - u‖ ^ 2) * Real.exp (-(2 * s) * ‖y - u‖ ^ 2) =
      Real.exp (-(s * ‖x - y‖ ^ 2)) * Real.exp (-(4 * s) * ‖u - (1 / 2 : ℝ) • (x + y)‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have hpar := parallelogram_law_with_norm ℝ (x - u) (y - u)
  have h1 : x - y = (x - u) - (y - u) := by abel
  have h2 : u - (1 / 2 : ℝ) • (x + y) = -((1 / 2 : ℝ) • ((x - u) + (y - u))) := by module
  have h3 : ‖u - (1 / 2 : ℝ) • (x + y)‖ = (1 / 2 : ℝ) * ‖(x - u) + (y - u)‖ := by
    rw [h2, norm_neg, norm_smul]
    norm_num
  have key : ‖x - u‖ ^ 2 + ‖y - u‖ ^ 2 = ‖x - y‖ ^ 2 / 2 + 2 * ‖u - (1 / 2 : ℝ) • (x + y)‖ ^ 2 := by
    rw [h1, h3]
    nlinarith [hpar]
  linear_combination (-(2 * s)) * key

/-- Gaussian convolution identity: `int_u g_s(x-u) g_s(y-u) du = (pi/(4s))^{3/2} exp(-s|x-y|^2)`. -/
lemma thb_gauss_conv {s : ℝ} (hs : 0 < s) (x y : Pos) :
    ∫ u : Pos, Real.exp (-(2 * s) * ‖x - u‖ ^ 2) * Real.exp (-(2 * s) * ‖y - u‖ ^ 2) =
      (Real.pi / (4 * s)) ^ ((3 : ℝ) / 2) * Real.exp (-(s * ‖x - y‖ ^ 2)) := by
  simp_rw [thb_gg_pt (s := s) x y]
  have hsh := integral_sub_right_eq_self (μ := volume) (fun v : Pos => Real.exp (-(4 * s) * ‖v‖ ^ 2))
    ((1 / 2 : ℝ) • (x + y))
  rw [integral_const_mul, hsh, GaussianFourier.integral_rexp_neg_mul_sq_norm (b := 4 * s) (by linarith),
    finrank_euclideanSpace_fin]
  push_cast
  ring

/-- Integrability of `u -> g_s(x-u) g_s(y-u)`. -/
lemma thb_gg_integrable {s : ℝ} (hs : 0 < s) (x y : Pos) :
    Integrable (fun u : Pos => Real.exp (-(2 * s) * ‖x - u‖ ^ 2) * Real.exp (-(2 * s) * ‖y - u‖ ^ 2)) := by
  have h := ((thb_int_gauss (b := 4 * s) (by linarith)).comp_sub_right ((1 / 2 : ℝ) • (x + y))).const_mul
    (Real.exp (-(s * ‖x - y‖ ^ 2)))
  refine h.congr (ae_of_all _ fun u => ?_)
  simp only [thb_gg_pt (s := s) x y u]

/-- Gamma integral: `int_{s>0} s^{-1/2} exp(-A s) ds = sqrt(pi) A^{-1/2}`. -/
lemma thb_gamma_half {A : ℝ} (hA : 0 < A) :
    ∫ s in Ioi (0 : ℝ), s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(A * s)) =
      Real.pi ^ (1 / 2 : ℝ) * A ^ (-(1 / 2) : ℝ) := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hA, Real.Gamma_one_half_eq, Real.sqrt_eq_rpow,
    one_div A, Real.inv_rpow hA.le, Real.rpow_neg hA.le]
  ring

/-- Gamma identity for the kernel: `(|v|^2 + r^2)^{-1/2} = pi^{-1/2} int_{s>0} s^{-1/2} e^{-s r^2} e^{-s|v|^2} ds`. -/
lemma thb_pow_mix {r : ℝ} (hr : 0 < r) (v : Pos) :
    (‖v‖ ^ 2 + r ^ 2) ^ (-(1 / 2 : ℝ)) =
      Real.pi ^ (-(1 / 2) : ℝ) * ∫ s in Ioi (0 : ℝ),
        s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(r ^ 2 * s)) * Real.exp (-(‖v‖ ^ 2 * s)) := by
  have hA : 0 < ‖v‖ ^ 2 + r ^ 2 := by positivity
  have e : ∀ s : ℝ, s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(r ^ 2 * s)) * Real.exp (-(‖v‖ ^ 2 * s)) =
      s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-((‖v‖ ^ 2 + r ^ 2) * s)) := by
    intro s
    rw [show -((‖v‖ ^ 2 + r ^ 2) * s) = -(r ^ 2 * s) + -(‖v‖ ^ 2 * s) by ring, Real.exp_add]
    ring
  simp_rw [e]
  rw [thb_gamma_half hA, ← mul_assoc, ← Real.rpow_add Real.pi_pos]
  norm_num

end ChaosF
