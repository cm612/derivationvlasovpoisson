module

public import ChaosF.Final.Proofs.ThbJ

/-! # Thermal part, B4 (a3): the kernel `W_r` is a positive Gaussian mixture; its centred sums are nonnegative.

`thb_wt r s` (weight, `|s|` makes it globally nonnegative), `thb_phi p x = exp(-2|s| |x-u|^2)` for `p = (s,u)`,
`thb_rho` the product `ds|_{s>0} x du`.  Then `(|x-y|^2+r^2)^{-1/2} = int thb_wt phi_x phi_y drho` (`thb_W_rep`),
so `ThbMix` holds and `thb_mix_centre_PD` gives nonnegativity of the centred `W_r` sums (`thb_W_centre_PD`),
and `thb_W_pairSum_lower`: `charge N * pairSum univ (centreKernel mu W_r) Z >= -1/r`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- Weight of the Gaussian mixture of `W_r`. -/
noncomputable def thb_wt (r s : ℝ) : ℝ :=
  Real.pi ^ (-(1 / 2) : ℝ) * |s| ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(r ^ 2 * |s|)) * (4 * |s| / Real.pi) ^ ((3 : ℝ) / 2)

/-- Gaussian `g_s(x - u) = exp(-2|s||x-u|^2)` indexed by `p = (s,u)`. -/
noncomputable def thb_phi (p : ℝ × Pos) (x : Pos) : ℝ :=
  Real.exp (-(2 * |p.1|) * ‖x - p.2‖ ^ 2)

/-- The measure `ds |_{s>0} x du` on mixture parameters. -/
noncomputable abbrev thb_rho : Measure (ℝ × Pos) :=
  (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure Pos)

lemma thb_wt_nonneg (r s : ℝ) : 0 ≤ thb_wt r s := by
  unfold thb_wt
  positivity

lemma thb_phi_nonneg (p : ℝ × Pos) (x : Pos) : 0 ≤ thb_phi p x := (Real.exp_pos _).le

lemma thb_phi_le_one (p : ℝ × Pos) (x : Pos) : thb_phi p x ≤ 1 := by
  unfold thb_phi
  apply Real.exp_le_one_iff.2
  have h1 : 0 ≤ 2 * |p.1| := by positivity
  have h2 : 0 ≤ ‖x - p.2‖ ^ 2 := by positivity
  rw [neg_mul]
  exact neg_nonpos.2 (mul_nonneg h1 h2)

lemma thb_phi_meas : Measurable (fun q : (ℝ × Pos) × Pos => thb_phi q.1 q.2) := by
  unfold thb_phi
  fun_prop

lemma thb_wt_meas (r : ℝ) : Measurable (fun p : ℝ × Pos => thb_wt r p.1) := by
  unfold thb_wt
  fun_prop

/-- Gaussian integral in one variable, with the shift `x - u`. -/
lemma thb_u_gauss {s : ℝ} (hs : 0 < s) (x : Pos) :
    ∫ u : Pos, Real.exp (-(2 * s) * ‖x - u‖ ^ 2) = (Real.pi / (2 * s)) ^ ((3 : ℝ) / 2) := by
  rw [integral_sub_left_eq_self (μ := volume) (fun v : Pos => Real.exp (-(2 * s) * ‖v‖ ^ 2)) x,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by linarith), finrank_euclideanSpace_fin]
  push_cast
  rfl

/-- The weight times the Gaussian normalisation, for `s > 0`. -/
lemma thb_wt_pos_eq {r s : ℝ} (hs : 0 < s) :
    thb_wt r s * (Real.pi / (4 * s)) ^ ((3 : ℝ) / 2) =
      Real.pi ^ (-(1 / 2) : ℝ) * (s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(r ^ 2 * s))) := by
  unfold thb_wt
  rw [abs_of_pos hs]
  have hc : (4 * s / Real.pi) ^ ((3 : ℝ) / 2) * (Real.pi / (4 * s)) ^ ((3 : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have : 4 * s / Real.pi * (Real.pi / (4 * s)) = 1 := by
      field_simp
    rw [this, Real.one_rpow]
  calc Real.pi ^ (-(1 / 2) : ℝ) * s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(r ^ 2 * s)) *
        (4 * s / Real.pi) ^ ((3 : ℝ) / 2) * (Real.pi / (4 * s)) ^ ((3 : ℝ) / 2)
      = Real.pi ^ (-(1 / 2) : ℝ) * (s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(r ^ 2 * s))) *
        ((4 * s / Real.pi) ^ ((3 : ℝ) / 2) * (Real.pi / (4 * s)) ^ ((3 : ℝ) / 2)) := by ring
    _ = _ := by rw [hc, mul_one]

/-- Integrability of `s^{-1/2} exp(-A s)` on `(0, infinity)`. -/
lemma thb_int_half {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun s : ℝ => s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(A * s))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (1 : ℝ) / 2 - 1) (b := A)
    (by norm_num) one_pos hA
  refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

/-- Slice of the pair integral: `int_u w(s) g_s(x-u) g_s(y-u) du = pi^{-1/2} s^{-1/2} e^{-r^2 s} e^{-|x-y|^2 s}`. -/
lemma thb_pair_slice {r s : ℝ} (hs : 0 < s) (x y : Pos) :
    ∫ u : Pos, thb_wt r (s, u).1 * thb_phi (s, u) x * thb_phi (s, u) y =
      Real.pi ^ (-(1 / 2) : ℝ) * (s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(r ^ 2 * s)) *
        Real.exp (-(‖x - y‖ ^ 2 * s))) := by
  have e : ∀ u : Pos, thb_wt r (s, u).1 * thb_phi (s, u) x * thb_phi (s, u) y =
      thb_wt r s * (Real.exp (-(2 * s) * ‖x - u‖ ^ 2) * Real.exp (-(2 * s) * ‖y - u‖ ^ 2)) := by
    intro u
    simp only [thb_phi, abs_of_pos hs]
    ring
  simp_rw [e]
  rw [integral_const_mul, thb_gauss_conv hs x y, ← mul_assoc, thb_wt_pos_eq hs,
    show -(‖x - y‖ ^ 2 * s) = -(s * ‖x - y‖ ^ 2) by ring]
  ring

lemma thb_single_slice {r s : ℝ} (hs : 0 < s) (x : Pos) :
    ∫ u : Pos, thb_wt r (s, u).1 * thb_phi (s, u) x = thb_wt r s * (Real.pi / (2 * s)) ^ ((3 : ℝ) / 2) := by
  have e : ∀ u : Pos, thb_wt r (s, u).1 * thb_phi (s, u) x =
      thb_wt r s * Real.exp (-(2 * s) * ‖x - u‖ ^ 2) := by
    intro u
    simp only [thb_phi, abs_of_pos hs]
  simp_rw [e]
  rw [integral_const_mul, thb_u_gauss hs x]

/-- The one-variable mixture weight is integrable on `(0, infinity)`. -/
lemma thb_single_weight_int {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => thb_wt r s * (Real.pi / (2 * s)) ^ ((3 : ℝ) / 2)) (Ioi 0) := by
  have h : IntegrableOn (fun s : ℝ => (2 ^ ((3 : ℝ) / 2) * Real.pi ^ (-(1 / 2) : ℝ)) *
      (s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-(r ^ 2 * s)))) (Ioi 0) :=
    Integrable.const_mul (thb_int_half (A := r ^ 2) (by positivity)) _
  refine IntegrableOn.congr_fun h (fun s hs => ?_) measurableSet_Ioi
  have hs' : (0 : ℝ) < s := hs
  have e : Real.pi / (2 * s) = 2 * (Real.pi / (4 * s)) := by
    field_simp
    ring
  have key := thb_wt_pos_eq (r := r) hs'
  rw [e, Real.mul_rpow (by norm_num) (by positivity)]
  linear_combination (-(2 ^ ((3 : ℝ) / 2))) * key

lemma thb_phi_meas' (x : Pos) : Measurable (fun p : ℝ × Pos => thb_phi p x) := by
  unfold thb_phi
  fun_prop

lemma thb_pair_int {r : ℝ} (hr : 0 < r) (x y : Pos) :
    Integrable (fun p : ℝ × Pos => thb_wt r p.1 * thb_phi p x * thb_phi p y) thb_rho := by
  have hF : Measurable (fun p : ℝ × Pos => thb_wt r p.1 * thb_phi p x * thb_phi p y) :=
    ((thb_wt_meas r).mul (thb_phi_meas' x)).mul (thb_phi_meas' y)
  rw [integrable_prod_iff hF.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : (0 : ℝ) < s := hs
    refine (Integrable.const_mul (thb_gg_integrable hs' x y) (thb_wt r s)).congr (ae_of_all _ fun u => ?_)
    simp only [thb_phi, abs_of_pos hs']
    ring
  · have hA : 0 < r ^ 2 + ‖x - y‖ ^ 2 := by positivity
    have hT : IntegrableOn (fun s : ℝ => Real.pi ^ (-(1 / 2) : ℝ) *
        (s ^ ((1 : ℝ) / 2 - 1) * Real.exp (-((r ^ 2 + ‖x - y‖ ^ 2) * s)))) (Ioi 0) :=
      Integrable.const_mul (thb_int_half hA) _
    refine IntegrableOn.congr_fun hT (fun s hs => ?_) measurableSet_Ioi
    have hs' : (0 : ℝ) < s := hs
    have hn : ∀ u : Pos, ‖thb_wt r (s, u).1 * thb_phi (s, u) x * thb_phi (s, u) y‖ =
        thb_wt r (s, u).1 * thb_phi (s, u) x * thb_phi (s, u) y := fun u =>
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg (thb_wt_nonneg _ _) (thb_phi_nonneg _ _))
        (thb_phi_nonneg _ _))
    simp only [hn]
    rw [thb_pair_slice hs' x y]
    rw [show -((r ^ 2 + ‖x - y‖ ^ 2) * s) = -(r ^ 2 * s) + -(‖x - y‖ ^ 2 * s) by ring, Real.exp_add]
    ring

lemma thb_single_int {r : ℝ} (hr : 0 < r) (x : Pos) :
    Integrable (fun p : ℝ × Pos => thb_wt r p.1 * thb_phi p x) thb_rho := by
  have hF : Measurable (fun p : ℝ × Pos => thb_wt r p.1 * thb_phi p x) :=
    (thb_wt_meas r).mul (thb_phi_meas' x)
  rw [integrable_prod_iff hF.aestronglyMeasurable]
  have hn : ∀ p : ℝ × Pos, ‖thb_wt r p.1 * thb_phi p x‖ = thb_wt r p.1 * thb_phi p x := fun p =>
    Real.norm_of_nonneg (mul_nonneg (thb_wt_nonneg _ _) (thb_phi_nonneg _ _))
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : (0 : ℝ) < s := hs
    refine (Integrable.const_mul ((thb_int_gauss (b := 2 * s) (by linarith)).comp_sub_left x)
      (thb_wt r s)).congr (ae_of_all _ fun u => ?_)
    simp only [thb_phi, abs_of_pos hs']
  · refine IntegrableOn.congr_fun (thb_single_weight_int hr) (fun s hs => ?_) measurableSet_Ioi
    have hs' : (0 : ℝ) < s := hs
    rw [← thb_single_slice hs' x]
    congr 1
    funext u
    exact (Real.norm_of_nonneg (mul_nonneg (thb_wt_nonneg _ _) (thb_phi_nonneg _ _))).symm

lemma thb_single_integral {r : ℝ} (hr : 0 < r) (x : Pos) :
    ∫ p, thb_wt r p.1 * thb_phi p x ∂thb_rho = ∫ s in Ioi (0 : ℝ), thb_wt r s * (Real.pi / (2 * s)) ^ ((3 : ℝ) / 2) := by
  rw [integral_prod _ (thb_single_int hr x)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : (0 : ℝ) < s := hs
  exact thb_single_slice hs' x

/-- The Gaussian mixture representation of `W_r`. -/
theorem thb_W_rep {r : ℝ} (hr : 0 < r) (x y : Pos) :
    (‖x - y‖ ^ 2 + r ^ 2) ^ (-(1 / 2 : ℝ)) =
      ∫ p, thb_wt r p.1 * thb_phi p x * thb_phi p y ∂thb_rho := by
  rw [thb_pow_mix hr (x - y), integral_prod _ (thb_pair_int hr x y), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs' : (0 : ℝ) < s := hs
  exact (thb_pair_slice hs' x y).symm

/-- The positive mixture structure of `W_r`. -/
theorem thb_mix_W {r : ℝ} (hr : 0 < r) :
    ThbMix thb_rho (fun p : ℝ × Pos => thb_wt r p.1) thb_phi
      (∫ s in Ioi (0 : ℝ), thb_wt r s * (Real.pi / (2 * s)) ^ ((3 : ℝ) / 2)) where
  w0 := fun p => thb_wt_nonneg r p.1
  wm := thb_wt_meas r
  φ0 := thb_phi_nonneg
  φ1 := thb_phi_le_one
  φm := thb_phi_meas
  int := fun x => thb_single_int hr x
  bdd := fun x => le_of_eq (thb_single_integral hr x)

theorem thb_W_centre_PD {r : ℝ} (hr : 0 < r) (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ}
    (Z : Fin N → Phase) :
    0 ≤ ∑ i, ∑ j, centreKernel μ (thb_W r) (Z i) (Z j) := by
  have hfun : thb_W r = fun z z' : Phase => ∫ p, thb_wt r p.1 * thb_phi p z.1 * thb_phi p z'.1 ∂thb_rho := by
    funext z z'
    unfold thb_W
    exact thb_W_rep hr z.1 z'.1
  rw [hfun]
  exact thb_mix_centre_PD (thb_mix_W hr) μ Z

lemma thb_meas_avg (μ : Measure Phase) [IsProbabilityMeasure μ] {f : Phase → ℝ} (hf : Measurable f)
    (h0 : ∀ a, 0 ≤ f a) {c : ℝ} (hc : ∀ a, f a ≤ c) : 0 ≤ ∫ a, f a ∂μ ∧ ∫ a, f a ∂μ ≤ c := by
  refine ⟨integral_nonneg h0, ?_⟩
  have hint : Integrable f μ := (integrable_const c).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (h0 a)]; exact hc a)
  have := integral_mono hint (integrable_const c) hc
  simpa using this

lemma thb_W_meas (r : ℝ) (z : Phase) : Measurable (fun a : Phase => thb_W r z a) := by
  unfold thb_W
  fun_prop

lemma thb_W_meas' (r : ℝ) (z : Phase) : Measurable (fun a : Phase => thb_W r a z) := by
  unfold thb_W
  fun_prop

lemma thb_W2_meas (r : ℝ) : Measurable (fun p : Phase × Phase => thb_W r p.1 p.2) := by
  unfold thb_W
  fun_prop

lemma thb_W_symm (r : ℝ) (z z' : Phase) : thb_W r z z' = thb_W r z' z := by
  unfold thb_W
  rw [norm_sub_rev]

lemma thb_W_avg {r : ℝ} (hr : 0 < r) (μ : Measure Phase) [IsProbabilityMeasure μ] (z : Phase) :
    0 ≤ ∫ a, thb_W r z a ∂μ ∧ ∫ a, thb_W r z a ∂μ ≤ 1 / r :=
  thb_meas_avg μ (thb_W_meas r z) (fun a => thb_W_nonneg r z a) (fun a => thb_W_le_inv hr z a)

lemma thb_W_avg' {r : ℝ} (hr : 0 < r) (μ : Measure Phase) [IsProbabilityMeasure μ] (z : Phase) :
    0 ≤ ∫ a, thb_W r a z ∂μ ∧ ∫ a, thb_W r a z ∂μ ≤ 1 / r :=
  thb_meas_avg μ (thb_W_meas' r z) (fun a => thb_W_nonneg r a z) (fun a => thb_W_le_inv hr a z)

lemma thb_W_avg2 {r : ℝ} (hr : 0 < r) (μ : Measure Phase) [IsProbabilityMeasure μ] :
    0 ≤ ∫ a, ∫ b, thb_W r a b ∂μ ∂μ ∧ ∫ a, ∫ b, thb_W r a b ∂μ ∂μ ≤ 1 / r :=
  thb_meas_avg μ ((thb_W2_meas r).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    (fun a => (thb_W_avg hr μ a).1) (fun a => (thb_W_avg hr μ a).2)

/-- Uniform bound `|W_r°| <= 2/r` for the centred kernel. -/
lemma thb_centre_abs {r : ℝ} (hr : 0 < r) (μ : Measure Phase) [IsProbabilityMeasure μ] (z z' : Phase) :
    |centreKernel μ (thb_W r) z z'| ≤ 2 / r := by
  unfold centreKernel
  have h1 := thb_W_avg hr μ z
  have h2 := thb_W_avg' hr μ z'
  have h3 := thb_W_avg2 hr μ
  have h4 : 0 ≤ thb_W r z z' ∧ thb_W r z z' ≤ 1 / r := ⟨thb_W_nonneg r z z', thb_W_le_inv hr z z'⟩
  rw [abs_le]
  have e2 : 2 / r = 2 * (1 / r) := by ring
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

lemma thb_centre_symm (U : Phase → Phase → ℝ) (hU : ∀ z z', U z z' = U z' z) (μ : Measure Phase)
    (z z' : Phase) : centreKernel μ U z z' = centreKernel μ U z' z := by
  unfold centreKernel
  have e1 : ∫ a, U z a ∂μ = ∫ a, U a z ∂μ := integral_congr_ae (ae_of_all _ fun a => hU z a)
  have e2 : ∫ a, U a z' ∂μ = ∫ a, U z' a ∂μ := integral_congr_ae (ae_of_all _ fun a => hU a z')
  rw [hU z z', e1, e2]
  ring

/-- Deterministic lower bound for the centred `W_r` part of the core sum. -/
theorem thb_W_pairSum_lower {r : ℝ} (hr : 0 < r) (μ : Measure Phase) [IsProbabilityMeasure μ] {N : ℕ}
    (hN : 1 ≤ N) (Z : Fin N → Phase) :
    -(1 / r) ≤ charge N * pairSum Finset.univ (centreKernel μ (thb_W r)) Z := by
  rw [thb_pairSum_eq]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlow := thb_pairsum_lower (fun i j => centreKernel μ (thb_W r) (Z i) (Z j))
    (fun i j => thb_centre_symm (thb_W r) (fun z z' => thb_W_symm r z z') μ (Z i) (Z j))
    (M := 2 / r) (fun i j => thb_centre_abs hr μ (Z i) (Z j)) (thb_W_centre_PD hr μ Z)
  calc -(1 / r) = (N : ℝ)⁻¹ * (-((N : ℝ) * (2 / r)) / 2) := by
        field_simp
    _ ≤ (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, centreKernel μ (thb_W r) (Z i) (Z j) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

end ChaosF
