module

public import VPFPChaos.Limit.Translate
public import VPFPChaos.Limit.KernelLemma

/-!
# Semigroup property of the free transport (blueprint G6, part 1)

Vector Gaussian convolution on `Pos`, the product identity for the shear kernel, the kernel identity
`∫ Γ_b(q) Γ_a(Y - c(q)) dq = Γ_{a+b}(Y)`, and the semigroup identity `S_{a+b} = S_a S_b` for the free
transport `Sfree`, almost everywhere for integrable `h`.

Main declarations: `gam_kernel_identity`, `shearPt_shearPt`, `Sfree_semigroup`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Real
open scoped NNReal ENNReal

/-- Completing the square, three terms (pure algebra on an inner product space). -/
theorem sq_complete3 (α β γ : ℝ) (u v w y : Pos) (hP : α + β + γ ≠ 0) :
    α * ‖y - u‖ ^ 2 + β * ‖y - v‖ ^ 2 + γ * ‖y - w‖ ^ 2
      = (α + β + γ) * ‖y - (α + β + γ)⁻¹ • (α • u + β • v + γ • w)‖ ^ 2
        + (α * ‖u‖ ^ 2 + β * ‖v‖ ^ 2 + γ * ‖w‖ ^ 2
          - (α + β + γ)⁻¹ * ‖α • u + β • v + γ • w‖ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm y u, real_inner_comm y v, real_inner_comm y w, real_inner_comm u v,
    real_inner_comm u w, real_inner_comm v w]
  field_simp
  ring

/-- The Gaussian integral with centre `c`: `∫ exp(-P‖y-c‖²) = (π/P)^{3/2}`. -/
theorem integral_gauss_center {P : ℝ} (hP : 0 < P) (c : Pos) :
    ∫ y : Pos, Real.exp (-P * ‖y - c‖ ^ 2) = (Real.pi / P) ^ ((3 : ℝ) / 2) := by
  rw [← integral_gauss_pos hP]
  exact integral_sub_right_eq_self (fun y : Pos => Real.exp (-P * ‖y‖ ^ 2)) c

/-- The Gaussian density with variance parameter `s`, as in `gamA`, `gamB`. -/
noncomputable def gaussDens (s : ℝ) (x : Pos) : ℝ :=
  (2 * Real.pi * s) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / (2 * s)))

theorem rpow_neg32_mul {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    X ^ (-(3 : ℝ) / 2) * Y ^ (-(3 : ℝ) / 2) = (X * Y) ^ (-(3 : ℝ) / 2) := by
  rw [Real.mul_rpow hX.le hY.le]

theorem rpow_neg32_pi_div {P : ℝ} (hP : 0 < P) :
    (Real.pi / P) ^ ((3 : ℝ) / 2) = (P / Real.pi) ^ (-(3 : ℝ) / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [show Real.pi / P = (P / Real.pi)⁻¹ by field_simp, Real.inv_rpow (by positivity),
    show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]

/-- Constant identity: `2 S A B P = s_T t_T` (the rpow prefactor of the kernel identity). -/
theorem gauss_const_identity (σ ta tb : ℝ) (hσ : 0 < σ) (hta : 0 < ta) (htb : 0 < tb) :
    2 * (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6) * (2 * σ * ta) * (2 * σ * tb)
        * (((ta + tb) / 2) ^ 2 / (2 * (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6))
          + 1 / (2 * (2 * σ * ta)) + 1 / (2 * (2 * σ * tb)))
      = (σ * (ta + tb) ^ 3 / 6) * (2 * σ * (ta + tb)) := by
  have hS : σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6 ≠ 0 := by positivity
  field_simp
  ring

/-- Exponent of the three-Gaussian product in `b`: the completed-square constant `R`. -/
theorem gauss_R_identity (σ ta tb : ℝ) (hσ : 0 < σ) (hta : 0 < ta) (htb : 0 < tb) (x0 Y2 : Pos) :
    let T := ta + tb
    let vS := σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6
    let α1 := (T / 2) ^ 2 / (2 * vS)
    let α2 := 1 / (2 * (2 * σ * ta))
    let α3 := 1 / (2 * (2 * σ * tb))
    let P := α1 + α2 + α3
    let u1 := (2 / T) • x0
    α1 * ‖u1‖ ^ 2 + α2 * ‖Y2‖ ^ 2 + α3 * ‖(0 : Pos)‖ ^ 2
        - P⁻¹ * ‖α1 • u1 + α2 • Y2 + α3 • (0 : Pos)‖ ^ 2
      = ‖x0 - (tb / 2) • Y2‖ ^ 2 / (2 * (σ * T ^ 3 / 6)) + ‖Y2‖ ^ 2 / (2 * (2 * σ * T)) := by
  intro T vS α1 α2 α3 P u1
  have hT : 0 < T := by positivity
  have hS : 0 < vS := by positivity
  simp only [α1, α2, α3, P, u1, norm_zero, smul_zero, add_zero, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right]
  rw [real_inner_comm Y2 x0]
  simp only [T, vS]
  field_simp
  ring

/-- Weight of `‖b - ·‖²` in the completed square (first term). -/
noncomputable def gaussAl1 (σ ta tb : ℝ) : ℝ :=
  ((ta + tb) / 2) ^ 2 / (2 * (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6))

noncomputable def gaussAl2 (σ ta : ℝ) : ℝ := 1 / (2 * (2 * σ * ta))

noncomputable def gaussAl3 (σ tb : ℝ) : ℝ := 1 / (2 * (2 * σ * tb))

noncomputable def gaussP (σ ta tb : ℝ) : ℝ := gaussAl1 σ ta tb + gaussAl2 σ ta + gaussAl3 σ tb

noncomputable def gaussCen (σ ta tb : ℝ) (x0 Y2 : Pos) : Pos :=
  (gaussP σ ta tb)⁻¹ • (gaussAl1 σ ta tb • ((2 / (ta + tb)) • x0) + gaussAl2 σ ta • Y2
    + gaussAl3 σ tb • (0 : Pos))

noncomputable def gaussR (σ ta tb : ℝ) (x0 Y2 : Pos) : ℝ :=
  ‖x0 - (tb / 2) • Y2‖ ^ 2 / (2 * (σ * (ta + tb) ^ 3 / 6)) + ‖Y2‖ ^ 2 / (2 * (2 * σ * (ta + tb)))

/-- The product of the three Gaussians in `b`, completed to one Gaussian. -/
theorem gauss_three_product {σ ta tb : ℝ} (hσ : 0 < σ) (hta : 0 < ta) (htb : 0 < tb) (x0 Y2 b : Pos) :
    gaussDens (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6) (x0 - ((ta + tb) / 2) • b)
        * (gaussDens (2 * σ * ta) (Y2 - b) * gaussDens (2 * σ * tb) b)
      = ((2 * Real.pi * (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6)) ^ (-(3 : ℝ) / 2)
          * ((2 * Real.pi * (2 * σ * ta)) ^ (-(3 : ℝ) / 2)
            * (2 * Real.pi * (2 * σ * tb)) ^ (-(3 : ℝ) / 2)))
        * Real.exp (-gaussR σ ta tb x0 Y2) * Real.exp (-(gaussP σ ta tb * ‖b - gaussCen σ ta tb x0 Y2‖ ^ 2)) := by
  have hT : 0 < ta + tb := by linarith
  have hS : 0 < σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6 := by positivity
  have hA : 0 < 2 * σ * ta := by positivity
  have hB : 0 < 2 * σ * tb := by positivity
  have hnorm1 : ‖x0 - ((ta + tb) / 2) • b‖ ^ 2 / (2 * (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6))
      = gaussAl1 σ ta tb * ‖b - (2 / (ta + tb)) • x0‖ ^ 2 := by
    have e : x0 - ((ta + tb) / 2) • b = ((ta + tb) / 2) • ((2 / (ta + tb)) • x0 - b) := by
      rw [smul_sub, smul_smul, show (ta + tb) / 2 * (2 / (ta + tb)) = 1 by field_simp, one_smul]
    rw [e, norm_smul, norm_sub_rev, Real.norm_of_nonneg (by positivity), gaussAl1]
    field_simp
  have hnorm2 : ‖Y2 - b‖ ^ 2 / (2 * (2 * σ * ta)) = gaussAl2 σ ta * ‖b - Y2‖ ^ 2 := by
    rw [norm_sub_rev, gaussAl2]; ring
  have hnorm3 : ‖b‖ ^ 2 / (2 * (2 * σ * tb)) = gaussAl3 σ tb * ‖b - (0 : Pos)‖ ^ 2 := by
    rw [sub_zero, gaussAl3]; ring
  have hsq := sq_complete3 (gaussAl1 σ ta tb) (gaussAl2 σ ta) (gaussAl3 σ tb) ((2 / (ta + tb)) • x0) Y2
    (0 : Pos) b (by
      unfold gaussAl1 gaussAl2 gaussAl3; positivity)
  have hR := gauss_R_identity σ ta tb hσ hta htb x0 Y2
  have hE : -(‖x0 - ((ta + tb) / 2) • b‖ ^ 2 / (2 * (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6)))
      + -(‖Y2 - b‖ ^ 2 / (2 * (2 * σ * ta))) + -(‖b‖ ^ 2 / (2 * (2 * σ * tb)))
      = -(gaussP σ ta tb * ‖b - gaussCen σ ta tb x0 Y2‖ ^ 2) + -gaussR σ ta tb x0 Y2 := by
    rw [hnorm1, hnorm2, hnorm3]
    simp only [gaussP, gaussCen, gaussR, gaussAl1, gaussAl2, gaussAl3, sub_zero, norm_zero, smul_zero,
      add_zero, mul_zero, zero_mul] at hR hsq ⊢
    linear_combination (-1 : ℝ) * hsq + (-1 : ℝ) * hR
  unfold gaussDens
  calc _ = ((2 * Real.pi * (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6)) ^ (-(3 : ℝ) / 2)
          * ((2 * Real.pi * (2 * σ * ta)) ^ (-(3 : ℝ) / 2)
            * (2 * Real.pi * (2 * σ * tb)) ^ (-(3 : ℝ) / 2)))
          * (Real.exp (-(‖x0 - ((ta + tb) / 2) • b‖ ^ 2 / (2 * (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6))))
            * Real.exp (-(‖Y2 - b‖ ^ 2 / (2 * (2 * σ * ta))))
            * Real.exp (-(‖b‖ ^ 2 / (2 * (2 * σ * tb))))) := by ring
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, hE, Real.exp_add]
      ring

/-- `exp` identity for the convolution. -/
theorem gauss_expo_conv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Pos) :
    -(‖x - y‖ ^ 2 / (2 * s)) + -(‖y‖ ^ 2 / (2 * t))
      = -((s + t) / (2 * s * t)) * ‖y - (t / (s + t)) • x‖ ^ 2 + -(‖x‖ ^ 2 / (2 * (s + t))) := by
  have hs' := hs.ne'
  have ht' := ht.ne'
  have hst : s + t ≠ 0 := by positivity
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  rw [real_inner_comm y x]
  field_simp
  ring

/-- The convolution integrand is a constant times a centred Gaussian: integrable. -/
theorem gaussDens_conv_integrable {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Pos) :
    Integrable (fun y : Pos => gaussDens s (x - y) * gaussDens t y) := by
  have hst : 0 < s + t := by linarith
  have hP : 0 < (s + t) / (2 * s * t) := by positivity
  have hint : ∀ y : Pos, gaussDens s (x - y) * gaussDens t y
      = ((2 * Real.pi * s) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * t) ^ (-(3 : ℝ) / 2)
          * Real.exp (-(‖x‖ ^ 2 / (2 * (s + t)))))
        * Real.exp (-((s + t) / (2 * s * t)) * ‖y - (t / (s + t)) • x‖ ^ 2) := by
    intro y
    have e := gauss_expo_conv hs ht x y
    rw [show gaussDens s (x - y) * gaussDens t y
        = (2 * Real.pi * s) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * t) ^ (-(3 : ℝ) / 2)
          * (Real.exp (-(‖x - y‖ ^ 2 / (2 * s))) * Real.exp (-(‖y‖ ^ 2 / (2 * t)))) by
      unfold gaussDens; ring, ← Real.exp_add, e, Real.exp_add]
    ring
  simp_rw [hint]
  exact ((integrable_gauss_pos hP).comp_sub_right ((t / (s + t)) • x)).const_mul _

/-- Convolution of Gaussian densities: `∫ g_s(x - y) g_t(y) dy = g_{s+t}(x)`. -/
theorem gaussDens_conv {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Pos) :
    ∫ y : Pos, gaussDens s (x - y) * gaussDens t y = gaussDens (s + t) x := by
  have hst : 0 < s + t := by linarith
  have hP : 0 < (s + t) / (2 * s * t) := by positivity
  have hint : ∀ y : Pos, gaussDens s (x - y) * gaussDens t y
      = ((2 * Real.pi * s) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * t) ^ (-(3 : ℝ) / 2)
          * Real.exp (-(‖x‖ ^ 2 / (2 * (s + t)))))
        * Real.exp (-((s + t) / (2 * s * t)) * ‖y - (t / (s + t)) • x‖ ^ 2) := by
    intro y
    have e := gauss_expo_conv hs ht x y
    rw [show gaussDens s (x - y) * gaussDens t y
        = (2 * Real.pi * s) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * t) ^ (-(3 : ℝ) / 2)
          * (Real.exp (-(‖x - y‖ ^ 2 / (2 * s))) * Real.exp (-(‖y‖ ^ 2 / (2 * t)))) by
      unfold gaussDens; ring, ← Real.exp_add, e, Real.exp_add]
    ring
  simp_rw [hint]
  rw [integral_const_mul, integral_gauss_center hP]
  unfold gaussDens
  rw [rpow_neg32_pi_div hP]
  have hbase : 2 * Real.pi * s * (2 * Real.pi * t) * ((s + t) / (2 * s * t) / Real.pi)
      = 2 * Real.pi * (s + t) := by
    field_simp
  have hC : (2 * Real.pi * s) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * t) ^ (-(3 : ℝ) / 2)
      * ((s + t) / (2 * s * t) / Real.pi) ^ (-(3 : ℝ) / 2)
      = (2 * Real.pi * (s + t)) ^ (-(3 : ℝ) / 2) := by
    rw [rpow_neg32_mul (by positivity) (by positivity), rpow_neg32_mul (by positivity) (by positivity),
      hbase]
  calc _ = ((2 * Real.pi * s) ^ (-(3 : ℝ) / 2) * (2 * Real.pi * t) ^ (-(3 : ℝ) / 2)
      * ((s + t) / (2 * s * t) / Real.pi) ^ (-(3 : ℝ) / 2))
        * Real.exp (-(‖x‖ ^ 2 / (2 * (s + t)))) := by ring
    _ = _ := by rw [hC]

/-- `gam` in terms of the Gaussian densities `gaussDens`. -/
theorem gam_eq_gaussDens {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (q : Pos × Pos) :
    gam σ τ q = gaussDens (σ * τ ^ 3 / 6) (q.1 - (τ / 2) • q.2) * gaussDens (2 * σ * τ) q.2 := by
  rw [gam_eq]
  unfold gamA gamB gaussDens
  congr 1
  · congr 1
    · congr 1
      field_simp
      ring
  · congr 1
    · congr 1
      ring
    · congr 1
      field_simp
      ring

/-- The integrand of the kernel identity, in the Gaussian form. -/
noncomputable def kernelF (σ ta tb : ℝ) (x0 Y2 : Pos) (p : Pos × Pos) : ℝ :=
  gaussDens (σ * tb ^ 3 / 6) (p.1 - (tb / 2) • p.2) * gaussDens (2 * σ * tb) p.2
    * (gaussDens (σ * ta ^ 3 / 6) (x0 - (p.1 + (ta / 2) • p.2)) * gaussDens (2 * σ * ta) (Y2 - p.2))

theorem kernelF_eq {σ ta tb : ℝ} (x0 Y2 a b : Pos) :
    kernelF σ ta tb x0 Y2 (a, b)
      = (gaussDens (2 * σ * tb) b * gaussDens (2 * σ * ta) (Y2 - b))
        * (gaussDens (σ * ta ^ 3 / 6) (x0 - ((ta + tb) / 2) • b - (a - (tb / 2) • b))
          * gaussDens (σ * tb ^ 3 / 6) (a - (tb / 2) • b)) := by
  unfold kernelF
  have e1 : x0 - (a + (ta / 2) • b) = x0 - ((ta + tb) / 2) • b - (a - (tb / 2) • b) := by
    module
  simp only []
  rw [e1]
  ring

/-- The inner (`a`) integral of `kernelF`: the convolution. -/
theorem kernelF_inner {σ ta tb : ℝ} (hσ : 0 < σ) (hta : 0 < ta) (htb : 0 < tb) (x0 Y2 : Pos)
    (b : Pos) :
    ∫ a : Pos, kernelF σ ta tb x0 Y2 (a, b)
      = gaussDens (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6) (x0 - ((ta + tb) / 2) • b)
        * (gaussDens (2 * σ * ta) (Y2 - b) * gaussDens (2 * σ * tb) b) := by
  have hsa : 0 < σ * ta ^ 3 / 6 := by positivity
  have hsb : 0 < σ * tb ^ 3 / 6 := by positivity
  simp only [kernelF_eq]
  rw [integral_const_mul, integral_sub_right_eq_self
    (fun u : Pos => gaussDens (σ * ta ^ 3 / 6) (x0 - ((ta + tb) / 2) • b - u) * gaussDens (σ * tb ^ 3 / 6) u)
    ((tb / 2) • b)]
  rw [gaussDens_conv hsa hsb (x0 - ((ta + tb) / 2) • b)]
  ring

/-- The constant of the kernel identity. -/
theorem gauss_const_kernel {σ ta tb : ℝ} (hσ : 0 < σ) (hta : 0 < ta) (htb : 0 < tb) :
    (2 * Real.pi * (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6)) ^ (-(3 : ℝ) / 2)
          * ((2 * Real.pi * (2 * σ * ta)) ^ (-(3 : ℝ) / 2)
            * (2 * Real.pi * (2 * σ * tb)) ^ (-(3 : ℝ) / 2))
        * (Real.pi / gaussP σ ta tb) ^ ((3 : ℝ) / 2)
      = (2 * Real.pi * (σ * (ta + tb) ^ 3 / 6)) ^ (-(3 : ℝ) / 2)
          * (2 * Real.pi * (2 * σ * (ta + tb))) ^ (-(3 : ℝ) / 2) := by
  have hP : 0 < gaussP σ ta tb := by
    unfold gaussP gaussAl1 gaussAl2 gaussAl3; positivity
  have hc := gauss_const_identity σ ta tb hσ hta htb
  rw [rpow_neg32_pi_div hP]
  have hbase : 2 * Real.pi * (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6) * ((2 * Real.pi * (2 * σ * ta))
      * (2 * Real.pi * (2 * σ * tb))) * (gaussP σ ta tb / Real.pi)
      = (2 * Real.pi * (σ * (ta + tb) ^ 3 / 6)) * (2 * Real.pi * (2 * σ * (ta + tb))) := by
    have e1 : 2 * Real.pi * (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6) * ((2 * Real.pi * (2 * σ * ta))
        * (2 * Real.pi * (2 * σ * tb))) * (gaussP σ ta tb / Real.pi)
        = 4 * Real.pi ^ 2 * (2 * (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6) * (2 * σ * ta) * (2 * σ * tb)
          * (((ta + tb) / 2) ^ 2 / (2 * (σ * ta ^ 3 / 6 + σ * tb ^ 3 / 6))
            + 1 / (2 * (2 * σ * ta)) + 1 / (2 * (2 * σ * tb)))) := by
      unfold gaussP gaussAl1 gaussAl2 gaussAl3
      have : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
      ring
    rw [e1, show (2 * Real.pi * (σ * (ta + tb) ^ 3 / 6)) * (2 * Real.pi * (2 * σ * (ta + tb)))
        = 4 * Real.pi ^ 2 * ((σ * (ta + tb) ^ 3 / 6) * (2 * σ * (ta + tb))) by ring, ← hc]
  rw [rpow_neg32_mul (by positivity) (by positivity), rpow_neg32_mul (by positivity) (by positivity),
    rpow_neg32_mul (by positivity) (by positivity), rpow_neg32_mul (by positivity) (by positivity), hbase]

/-- **Kernel identity (c).** `∫ Γ_b(q) Γ_a(Y - c(q)) dq = Γ_{a+b}(Y)`, with `c(q) = (q.1 + a q.2, q.2)`. -/
theorem gam_kernel_identity {σ ta tb : ℝ} (hσ : 0 < σ) (hta : 0 < ta) (htb : 0 < tb) (Y : Pos × Pos) :
    ∫ q : Pos × Pos, gam σ tb q * gam σ ta (Y.1 - (q.1 + ta • q.2), Y.2 - q.2)
      = gam σ (ta + tb) Y := by
  have hsa : 0 < σ * ta ^ 3 / 6 := by positivity
  have hsb : 0 < σ * tb ^ 3 / 6 := by positivity
  have hT : 0 < ta + tb := by linarith
  have hP : 0 < gaussP σ ta tb := by
    unfold gaussP gaussAl1 gaussAl2 gaussAl3; positivity
  have hF : ∀ q : Pos × Pos, gam σ tb q * gam σ ta (Y.1 - (q.1 + ta • q.2), Y.2 - q.2)
      = kernelF σ ta tb (Y.1 - (ta / 2) • Y.2) Y.2 q := by
    intro q
    rw [gam_eq_gaussDens hσ htb, gam_eq_gaussDens hσ hta]
    unfold kernelF
    dsimp only
    have e : Y.1 - (q.1 + ta • q.2) - (ta / 2) • (Y.2 - q.2)
        = Y.1 - (ta / 2) • Y.2 - (q.1 + (ta / 2) • q.2) := by module
    rw [e]
  have hnn : ∀ (a b : Pos), 0 ≤ kernelF σ ta tb (Y.1 - (ta / 2) • Y.2) Y.2 (a, b) := by
    intro a b
    unfold kernelF gaussDens
    dsimp only
    positivity
  have hcont : Measurable (kernelF σ ta tb (Y.1 - (ta / 2) • Y.2) Y.2) := by
    unfold kernelF gaussDens
    fun_prop
  have hint : Integrable (kernelF σ ta tb (Y.1 - (ta / 2) • Y.2) Y.2) (volume.prod volume) := by
    rw [integrable_prod_iff' hcont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun b => ?_, ?_⟩
    · simp only [kernelF_eq]
      exact ((gaussDens_conv_integrable hsa hsb (Y.1 - (ta / 2) • Y.2 - ((ta + tb) / 2) • b)).comp_sub_right
        ((tb / 2) • b)).const_mul _
    · have hn : (fun b : Pos => ∫ a : Pos, ‖kernelF σ ta tb (Y.1 - (ta / 2) • Y.2) Y.2 (a, b)‖)
          = fun b : Pos => ∫ a : Pos, kernelF σ ta tb (Y.1 - (ta / 2) • Y.2) Y.2 (a, b) :=
        funext fun b => integral_congr_ae (Filter.Eventually.of_forall fun a =>
          Real.norm_of_nonneg (hnn a b))
      rw [hn]
      simp only [kernelF_inner hσ hta htb (Y.1 - (ta / 2) • Y.2) Y.2,
        gauss_three_product hσ hta htb (Y.1 - (ta / 2) • Y.2) Y.2]
      have hG : Integrable (fun b : Pos =>
          Real.exp (-(gaussP σ ta tb * ‖b - gaussCen σ ta tb (Y.1 - (ta / 2) • Y.2) Y.2‖ ^ 2))) := by
        simpa only [neg_mul] using (integrable_gauss_pos hP).comp_sub_right
          (gaussCen σ ta tb (Y.1 - (ta / 2) • Y.2) Y.2)
      exact hG.const_mul _
  rw [Measure.volume_eq_prod Pos Pos]
  simp only [hF]
  rw [integral_prod_symm _ hint]
  simp only [kernelF_inner hσ hta htb (Y.1 - (ta / 2) • Y.2) Y.2,
    gauss_three_product hσ hta htb (Y.1 - (ta / 2) • Y.2) Y.2]
  rw [integral_const_mul]
  have hgauss : ∫ b : Pos, Real.exp (-(gaussP σ ta tb * ‖b - gaussCen σ ta tb (Y.1 - (ta / 2) • Y.2) Y.2‖ ^ 2))
      = (Real.pi / gaussP σ ta tb) ^ ((3 : ℝ) / 2) := by
    simp only [← neg_mul]
    exact integral_gauss_center hP _
  rw [hgauss, gam_eq_gaussDens hσ hT Y]
  have e2 : Y.1 - ((ta + tb) / 2) • Y.2 = Y.1 - (ta / 2) • Y.2 - (tb / 2) • Y.2 := by module
  rw [e2]
  have hk := gauss_const_kernel hσ hta htb
  unfold gaussDens gaussR
  rw [neg_add, Real.exp_add]
  linear_combination (Real.exp (-(‖Y.1 - (ta / 2) • Y.2 - (tb / 2) • Y.2‖ ^ 2
      / (2 * (σ * (ta + tb) ^ 3 / 6)))) * Real.exp (-(‖Y.2‖ ^ 2 / (2 * (2 * σ * (ta + tb)))))) * hk

/-! ## Two shears compose to one shear -/

/-- The displacement of two successive shear steps: `(a₁ + a₂ + τ_a b₂, b₁ + b₂)`. -/
def pairComp (τa : ℝ) (q₁ q₂ : Pos × Pos) : Pos × Pos :=
  (q₁.1 + q₂.1 + τa • q₂.2, q₁.2 + q₂.2)

/-- `shearPt τ_b q₂ (shearPt τ_a q₁ z') = shearPt (τ_a + τ_b) (pairComp τ_a q₁ q₂) z'`. -/
theorem shearPt_shearPt (τa τb : ℝ) (q₁ q₂ : Pos × Pos) (z : Phase) :
    shearPt τb q₂ (shearPt τa q₁ z) = shearPt (τa + τb) (pairComp τa q₁ q₂) z := by
  refine Prod.ext ?_ ?_
  · simp only [shearPt, pairComp]
    module
  · simp only [shearPt, pairComp]
    abel

/-- `pairComp` is the translate of `q₁` by the second factor's displacement. -/
theorem pairComp_eq_add (τa : ℝ) (q₁ q₂ : Pos × Pos) :
    pairComp τa q₁ q₂ = q₁ + (q₂.1 + τa • q₂.2, q₂.2) := by
  refine Prod.ext ?_ ?_ <;> simp only [pairComp, Prod.fst_add, Prod.snd_add] <;> abel

/-! ## Measure preservation in `q` and null modifications -/

/-- For fixed `z'`, `q ↦ shearPt τ q z'` preserves Lebesgue measure on `Phase`. -/
theorem shearPt_q_measurePreserving (τ : ℝ) (z' : Phase) :
    MeasurePreserving (fun q : Pos × Pos => shearPt τ q z') volume volume := by
  have hneg : ∀ d : Pos, MeasurePreserving (fun x : Pos => d - x) volume volume := by
    intro d
    have : (volume : Measure Pos).IsAddHaarMeasure := inferInstance
    have : LocallyCompactSpace Pos := inferInstance
    exact Measure.measurePreserving_sub_left volume d
  have hd : ∀ d : Phase, MeasurePreserving (fun p : Phase => d - p) volume volume := by
    intro d
    have h2 := (hneg d.1).prod (hneg d.2)
    have e : (fun p : Phase => d - p)
        = Prod.map (fun x : Pos => d.1 - x) (fun x : Pos => d.2 - x) := by
      funext p
      ext <;> simp
    rw [e]
    exact h2
  have e2 : (fun q : Pos × Pos => shearPt τ q z')
      = (fun p : Phase => (z'.1 - τ • z'.2, z'.2) - p)
        ∘ (fun z : Phase => (z.1 - τ • z.2, z.2)) := by
    funext q
    refine Prod.ext ?_ ?_ <;> simp only [shearPt, Function.comp_apply, Prod.fst_sub, Prod.snd_sub] <;> module
  rw [e2]
  exact (hd _).comp (measurePreserving_shear_elem τ)

/-- `Sfree` does not see a null modification of its argument: equality holds for every `z'`. -/
theorem Sfree_congr_ae {σ τ : ℝ} (hτ : 0 < τ) {h hm : Phase → ℝ} (hae : h =ᵐ[volume] hm)
    (z' : Phase) : Sfree σ τ h z' = Sfree σ τ hm z' := by
  rw [Sfree_eq σ τ hτ, Sfree_eq σ τ hτ]
  refine integral_congr_ae ?_
  filter_upwards [((shearPt_q_measurePreserving τ z').quasiMeasurePreserving).ae hae] with q hq
  simp only [hq]

/-! ## Measurability and integrability of the composed integrand -/

theorem gam_integrable_pos {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    Integrable (gam σ τ) := by
  have hint := integrable_shift_prod (integrable_gamA hσ hτ) (by unfold gamA; fun_prop)
    (integrable_gamB hσ hτ) (by unfold gamB; fun_prop) (fun b => (τ / 2) • b) (by fun_prop)
  have e : gam σ τ = fun q : Pos × Pos => gamA σ τ (q.1 - (τ / 2) • q.2) * gamB σ τ q.2 :=
    funext (gam_eq σ τ)
  rw [e]
  exact hint

/-- The composed integrand `F_{z'}(q₁, q₂) = Γ_a(q₁) Γ_b(q₂) h(shearPt (a+b) (q₁ ∘ q₂) z')`
is measurable in `(z', q₁, q₂)`. -/
theorem measurable_composed {σ a b : ℝ} {h : Phase → ℝ} (hh : Measurable h) :
    Measurable (fun x : Phase × (Phase × Phase) =>
      gam σ a x.2.1 * (gam σ b x.2.2 * h (shearPt (a + b) (pairComp a x.2.1 x.2.2) x.1))) := by
  have hsh : Measurable (fun x : Phase × (Phase × Phase) =>
      shearPt (a + b) (pairComp a x.2.1 x.2.2) x.1) := by
    unfold shearPt pairComp
    fun_prop
  exact ((gam_measurable σ a).comp (measurable_fst.comp measurable_snd)).mul
    (((gam_measurable σ b).comp (measurable_snd.comp measurable_snd)).mul (hh.comp hsh))

/-- Inner step of the Tonelli swap: translation of `q₁` by the second displacement. -/
theorem swap_lintegral_inner {σ a b : ℝ} {h : Phase → ℝ} (z' : Phase) (q₂ : Phase) :
    ∫⁻ y, ‖gam σ b q₂ * (gam σ a (y.1 - (q₂.1 + a • q₂.2), y.2 - q₂.2)
        * h (shearPt (a + b) y z'))‖ₑ
      = ∫⁻ q₁, ‖gam σ a q₁ * (gam σ b q₂ * h (shearPt (a + b) (pairComp a q₁ q₂) z'))‖ₑ := by
  have hT := lintegral_add_right_eq_self (μ := (volume : Measure Phase)) (fun y : Phase =>
    ‖gam σ a (y.1 - (q₂.1 + a • q₂.2), y.2 - q₂.2)‖ₑ * ‖h (shearPt (a + b) y z')‖ₑ)
    (q₂.1 + a • q₂.2, q₂.2)
  have h1 : ∀ x : Phase, (x + (q₂.1 + a • q₂.2, q₂.2)).1 - (q₂.1 + a • q₂.2) = x.1 :=
    fun x => by simp
  have h2 : ∀ x : Phase, (x + (q₂.1 + a • q₂.2, q₂.2)).2 - q₂.2 = x.2 :=
    fun x => by simp
  have hT' : ∫⁻ x : Phase, ‖gam σ a x‖ₑ * ‖h (shearPt (a + b) (x + (q₂.1 + a • q₂.2, q₂.2)) z')‖ₑ
      = ∫⁻ y : Phase, ‖gam σ a (y.1 - (q₂.1 + a • q₂.2), y.2 - q₂.2)‖ₑ * ‖h (shearPt (a + b) y z')‖ₑ := by
    rw [← hT]
    refine lintegral_congr fun x => ?_
    simp only [h1, h2]
  have hL : ∀ y : Phase, ‖gam σ b q₂ * (gam σ a (y.1 - (q₂.1 + a • q₂.2), y.2 - q₂.2)
      * h (shearPt (a + b) y z'))‖ₑ
      = ‖gam σ b q₂‖ₑ * (‖gam σ a (y.1 - (q₂.1 + a • q₂.2), y.2 - q₂.2)‖ₑ
        * ‖h (shearPt (a + b) y z')‖ₑ) := fun y => by
    rw [enorm_mul, enorm_mul]
  have hR : ∀ q₁ : Phase, ‖gam σ a q₁ * (gam σ b q₂ * h (shearPt (a + b) (pairComp a q₁ q₂) z'))‖ₑ
      = ‖gam σ b q₂‖ₑ * (‖gam σ a q₁‖ₑ
        * ‖h (shearPt (a + b) (q₁ + (q₂.1 + a • q₂.2, q₂.2)) z')‖ₑ) := fun q₁ => by
    rw [pairComp_eq_add, enorm_mul, enorm_mul]
    ring
  simp only [hL, hR]
  rw [lintegral_const_mul' _ _ enorm_ne_top, lintegral_const_mul' _ _ enorm_ne_top, hT']

/-- For fixed `z'`, the integrand `(q₁, q₂) ↦ Γ_a(q₁) Γ_b(q₂) h(shearPt (a+b) (q₁ ∘ q₂) z')` is
measurable. -/
theorem measurable_slice {σ a b : ℝ} {h : Phase → ℝ} (hh : Measurable h) (z' : Phase) :
    Measurable (fun p : Phase × Phase =>
      gam σ a p.1 * (gam σ b p.2 * h (shearPt (a + b) (pairComp a p.1 p.2) z'))) := by
  have hsh : Measurable (fun p : Phase × Phase => shearPt (a + b) (pairComp a p.1 p.2) z') := by
    unfold shearPt pairComp
    fun_prop
  exact ((gam_measurable σ a).comp measurable_fst).mul
    (((gam_measurable σ b).comp measurable_snd).mul (hh.comp hsh))

/-- The swapped integrand `(q₂, y) ↦ Γ_b(q₂) Γ_a(y - c(q₂)) h(shearPt (a+b) y z')` is integrable
whenever the composed integrand is (Tonelli plus translation invariance in `q₁`). -/
theorem swap_integrable {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b) {h : Phase → ℝ}
    (hh : Measurable h) (z' : Phase)
    (hint : Integrable (fun p : Phase × Phase =>
      gam σ a p.1 * (gam σ b p.2 * h (shearPt (a + b) (pairComp a p.1 p.2) z'))) (volume.prod volume)) :
    Integrable (fun x : Phase × Phase => gam σ b x.1 * (gam σ a (x.2.1 - (x.1.1 + a • x.1.2), x.2.2 - x.1.2)
      * h (shearPt (a + b) x.2 z'))) (volume.prod volume) := by
  have hmeas : Measurable (fun x : Phase × Phase => gam σ b x.1 * (gam σ a
      (x.2.1 - (x.1.1 + a • x.1.2), x.2.2 - x.1.2) * h (shearPt (a + b) x.2 z'))) := by
    refine (((gam_measurable σ b).comp measurable_fst)).mul
      (((gam_measurable σ a).comp ?_).mul (hh.comp ?_))
    · fun_prop
    · exact (measurable_shearPt_q (a + b) z').comp measurable_snd
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hfinF := hint.2
  unfold HasFiniteIntegral at hfinF ⊢
  have hcomp : ∀ q₁ q₂ : Phase, pairComp a q₁ q₂ = q₁ + (q₂.1 + a • q₂.2, q₂.2) :=
    fun q₁ q₂ => pairComp_eq_add a q₁ q₂
  calc ∫⁻ x : Phase × Phase, ‖gam σ b x.1 * (gam σ a (x.2.1 - (x.1.1 + a • x.1.2), x.2.2 - x.1.2)
          * h (shearPt (a + b) x.2 z'))‖ₑ ∂(volume.prod volume)
        = ∫⁻ q₂ : Phase, ∫⁻ y : Phase, ‖gam σ b q₂ * (gam σ a (y.1 - (q₂.1 + a • q₂.2), y.2 - q₂.2)
            * h (shearPt (a + b) y z'))‖ₑ := by
          rw [lintegral_prod _ hmeas.enorm.aemeasurable]
      _ = ∫⁻ q₂ : Phase, ∫⁻ q₁ : Phase, ‖gam σ a q₁ * (gam σ b q₂ * h (shearPt (a + b) (pairComp a q₁ q₂) z'))‖ₑ := by
          exact lintegral_congr fun q₂ => swap_lintegral_inner (σ := σ) (a := a) (b := b) (h := h) z' q₂
      _ = ∫⁻ p : Phase × Phase, ‖gam σ a p.1 * (gam σ b p.2 * h (shearPt (a + b) (pairComp a p.1 p.2) z'))‖ₑ := by
          exact (lintegral_prod_symm _ (measurable_slice (σ := σ) (a := a) (b := b) hh z').enorm.aemeasurable).symm
      _ < ⊤ := hfinF

/-- The semigroup identity at a fixed point `z'`, once the composed integrand is integrable. -/
theorem Sfree_semigroup_pt {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b)
    {h : Phase → ℝ} (hh : Measurable h) (z' : Phase)
    (hint : Integrable (fun p : Phase × Phase =>
      gam σ a p.1 * (gam σ b p.2 * h (shearPt (a + b) (pairComp a p.1 p.2) z'))) (volume.prod volume)) :
    Sfree σ (a + b) h z' = Sfree σ a (Sfree σ b h) z' := by
  have hT : 0 < a + b := add_pos ha hb
  have hR : Sfree σ a (Sfree σ b h) z'
      = ∫ p : Phase × Phase, gam σ a p.1 * (gam σ b p.2 * h (shearPt (a + b) (pairComp a p.1 p.2) z')) := by
    rw [Sfree_eq σ a ha, Measure.volume_eq_prod Phase Phase, integral_prod _ hint]
    refine integral_congr_ae (ae_of_all _ fun q₁ => ?_)
    dsimp only
    rw [Sfree_eq σ b hb, ← integral_const_mul]
    simp only [shearPt_shearPt]
  have hS : ∫ p : Phase × Phase, gam σ a p.1 * (gam σ b p.2 * h (shearPt (a + b) (pairComp a p.1 p.2) z'))
      = ∫ y : Phase, gam σ (a + b) y * h (shearPt (a + b) y z') := by
    rw [Measure.volume_eq_prod Phase Phase, integral_prod_symm _ hint]
    have hcomp : ∀ q₂ : Phase, ∫ q₁ : Phase, gam σ a q₁ * (gam σ b q₂
        * h (shearPt (a + b) (pairComp a q₁ q₂) z'))
        = gam σ b q₂ * ∫ y : Phase, gam σ a (y.1 - (q₂.1 + a • q₂.2), y.2 - q₂.2)
          * h (shearPt (a + b) y z') := by
      intro q₂
      have e : ∀ q₁ : Phase, gam σ a q₁ * (gam σ b q₂ * h (shearPt (a + b) (pairComp a q₁ q₂) z'))
          = gam σ b q₂ * (gam σ a ((q₁ + (q₂.1 + a • q₂.2, q₂.2)).1 - (q₂.1 + a • q₂.2),
              (q₁ + (q₂.1 + a • q₂.2, q₂.2)).2 - q₂.2)
            * h (shearPt (a + b) (q₁ + (q₂.1 + a • q₂.2, q₂.2)) z')) := by
        intro q₁
        rw [pairComp_eq_add]
        simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right, Prod.mk.eta]
        ring
      simp only [e]
      rw [integral_const_mul]
      congr 1
      exact integral_add_right_eq_self (fun y : Phase => gam σ a (y.1 - (q₂.1 + a • q₂.2), y.2 - q₂.2)
          * h (shearPt (a + b) y z')) (q₂.1 + a • q₂.2, q₂.2)
    have hcomp' : ∀ q₂ : Phase, ∫ q₁ : Phase, gam σ a q₁ * (gam σ b q₂
        * h (shearPt (a + b) (pairComp a q₁ q₂) z'))
        = ∫ y : Phase, gam σ b q₂ * (gam σ a (y.1 - (q₂.1 + a • q₂.2), y.2 - q₂.2)
          * h (shearPt (a + b) y z')) := by
      intro q₂
      rw [hcomp q₂, integral_const_mul]
    simp only [hcomp']
    have hI := swap_integrable hσ ha hb hh z' hint
    rw [integral_integral_swap (f := fun q₂ y => gam σ b q₂ * (gam σ a
        (y.1 - (q₂.1 + a • q₂.2), y.2 - q₂.2) * h (shearPt (a + b) y z'))) hI]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have hk := gam_kernel_identity hσ ha hb y
    calc ∫ q₂ : Phase, gam σ b q₂ * (gam σ a (y.1 - (q₂.1 + a • q₂.2), y.2 - q₂.2)
            * h (shearPt (a + b) y z'))
        = ∫ q₂ : Phase, (gam σ b q₂ * gam σ a (y.1 - (q₂.1 + a • q₂.2), y.2 - q₂.2))
            * h (shearPt (a + b) y z') := by
          congr 1
          funext q₂
          ring
      _ = (∫ q₂ : Phase, gam σ b q₂ * gam σ a (y.1 - (q₂.1 + a • q₂.2), y.2 - q₂.2))
            * h (shearPt (a + b) y z') := integral_mul_const _ _
      _ = gam σ (a + b) y * h (shearPt (a + b) y z') := by rw [hk]
  rw [hR, hS, Sfree_eq σ (a + b) hT h z']

/-- Semigroup identity almost everywhere, for a bounded-`L¹` measurable `h`. -/
theorem Sfree_semigroup_meas {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b)
    {h : Phase → ℝ} (hh : Measurable h) (hfin : ∫⁻ z', ‖h z'‖ₑ ≠ ⊤) :
    ∀ᵐ z' : Phase, Sfree σ (a + b) h z' = Sfree σ a (Sfree σ b h) z' := by
  have hmG := measurable_composed (σ := σ) (a := a) (b := b) hh
  have hnG := hmG.enorm
  have hpres : ∀ c : Phase, ∫⁻ z', ‖h (shearPt (a + b) c z')‖ₑ = ∫⁻ z', ‖h z'‖ₑ := fun c =>
    (shearPt_measurePreserving (a + b) c).lintegral_comp hh.enorm
  have hTot : ∫⁻ z', ∫⁻ p, ‖gam σ a p.1 * (gam σ b p.2
      * h (shearPt (a + b) (pairComp a p.1 p.2) z'))‖ₑ ∂(volume.prod volume) ≠ ⊤ := by
    rw [lintegral_lintegral_swap hnG.aemeasurable]
    have hin : ∀ p : Phase × Phase, ∫⁻ z', ‖gam σ a p.1 * (gam σ b p.2
        * h (shearPt (a + b) (pairComp a p.1 p.2) z'))‖ₑ
        = (‖gam σ a p.1‖ₑ * ‖gam σ b p.2‖ₑ) * ∫⁻ z', ‖h z'‖ₑ := by
      intro p
      have e : ∀ z' : Phase, ‖gam σ a p.1 * (gam σ b p.2
          * h (shearPt (a + b) (pairComp a p.1 p.2) z'))‖ₑ
          = (‖gam σ a p.1‖ₑ * ‖gam σ b p.2‖ₑ) * ‖h (shearPt (a + b) (pairComp a p.1 p.2) z')‖ₑ := by
        intro z'
        rw [enorm_mul, enorm_mul, mul_assoc]
      simp only [e]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top enorm_ne_top enorm_ne_top), hpres]
    simp only [hin]
    have hGa : ∫⁻ x, ‖gam σ a x‖ₑ < ⊤ := (gam_integrable_pos hσ ha).2
    have hGb : ∫⁻ x, ‖gam σ b x‖ₑ < ⊤ := (gam_integrable_pos hσ hb).2
    have hprod : ∫⁻ p : Phase × Phase, ‖gam σ a p.1‖ₑ * ‖gam σ b p.2‖ₑ ∂(volume.prod volume)
        = (∫⁻ x, ‖gam σ a x‖ₑ) * ∫⁻ y, ‖gam σ b y‖ₑ :=
      lintegral_prod_mul (gam_measurable σ a).enorm.aemeasurable (gam_measurable σ b).enorm.aemeasurable
    rw [lintegral_mul_const' _ _ hfin, hprod]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hGa.ne hGb.ne) hfin
  have hmeasF : Measurable (fun z' : Phase => ∫⁻ p, ‖gam σ a p.1 * (gam σ b p.2
      * h (shearPt (a + b) (pairComp a p.1 p.2) z'))‖ₑ ∂(volume.prod volume)) :=
    hnG.lintegral_prod_right'
  refine (ae_lt_top hmeasF hTot).mono fun z' hz' => ?_
  have hmz := measurable_slice (σ := σ) (a := a) (b := b) hh z'
  exact Sfree_semigroup_pt hσ ha hb hh z' ⟨hmz.aestronglyMeasurable, hz'⟩

/-- **Semigroup property of the free transport (G6, first part).** For integrable `h`, the
free transport satisfies `S_{a+b} h = S_a S_b h` almost everywhere on the phase space. -/
theorem Sfree_semigroup (σ a b : ℝ) (hσ : 0 < σ) (ha : 0 < a) (hb : 0 < b)
    {h : Phase → ℝ} (hh : Integrable h) :
    Sfree σ (a + b) h =ᵐ[volume] Sfree σ a (Sfree σ b h) := by
  have hmm : Measurable (hh.aestronglyMeasurable.mk h) :=
    hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : h =ᵐ[volume] hh.aestronglyMeasurable.mk h := hh.aestronglyMeasurable.ae_eq_mk
  have hcongr : (fun z => ‖hh.aestronglyMeasurable.mk h z‖ₑ) =ᵐ[volume] (fun z => ‖h z‖ₑ) :=
    (hae.fun_comp (fun x : ℝ => ‖x‖ₑ)).symm
  have hfin0 : ∫⁻ z', ‖h z'‖ₑ < ⊤ := hh.2
  have hfinm : ∫⁻ z', ‖hh.aestronglyMeasurable.mk h z'‖ₑ ≠ ⊤ := by
    rw [lintegral_congr_ae hcongr]
    exact hfin0.ne
  have hcore := Sfree_semigroup_meas hσ ha hb hmm hfinm
  have hfun : Sfree σ b h = Sfree σ b (hh.aestronglyMeasurable.mk h) :=
    funext (Sfree_congr_ae hb hae)
  have hfun2 : Sfree σ (a + b) h = Sfree σ (a + b) (hh.aestronglyMeasurable.mk h) :=
    funext (Sfree_congr_ae (add_pos ha hb) hae)
  filter_upwards [hcore] with z' hz'
  rw [hfun2, hfun]
  exact hz'

end VPFPChaos
