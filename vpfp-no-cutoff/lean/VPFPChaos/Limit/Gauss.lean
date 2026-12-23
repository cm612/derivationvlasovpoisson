module

public import VPFPChaos.Limit.Norms
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Group G, part 1: the Gaussian kernel of the free kinetic equation (blueprint `LIMIT.md`, G1-G2)

The kernel `Γ_τ(a, b)` of the free kinetic semigroup with velocity noise is the density of
`(a, b) = (√(2σ)∫_0^τ B_s ds, √(2σ) B_τ)`, written as `b ~ N(0, 2στ I)` and
`a - τb/2 ~ N(0, στ³/6 I)` independent. It factorises as `gam σ τ q = gamA σ τ (q.1 - (τ/2)•q.2) * gamB σ τ q.2`.

Main declarations: `gam`, `gamD`, `gamX` (definitions), `gam_eq`, `gam_nonneg`, `gam_integral`
(mass one), `gam_moments` (scaled moments, uniform in `τ ∈ (0,1]`), `gauss_mom_integrable`.
The shear operators are in `VPFPChaos.Limit.Shear`.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-! ## Gaussian integrability on `Pos` -/

/-- The Gaussian `exp(-β‖x‖²)` is integrable on `ℝ³` for `β > 0`. -/
theorem integrable_gauss_pos {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : Pos => Real.exp (-β * ‖x‖ ^ 2)) := by
  have h1 : Integrable (fun x : Fin 3 → ℝ => ∏ i, Real.exp (-β * (x i) ^ 2))
      (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) :=
    Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hβ)
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have hfun : (fun x : Fin 3 → ℝ => ∏ i, Real.exp (-β * (x i) ^ 2)) =
      (fun x : Pos => Real.exp (-β * ‖x‖ ^ 2)) ∘ (WithLp.toLp 2) := by
    funext x
    simp only [Function.comp_apply]
    rw [EuclideanSpace.norm_sq_eq, ← Real.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hfun, ← volume_pi] at h1
  exact (hmp.integrable_comp (by fun_prop)).mp h1

/-- Moments of the Gaussian: `(1 + ‖x‖)^k exp(-c‖x‖²)` is integrable on `ℝ³` for `c > 0`. -/
theorem gauss_mom_integrable {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun x : Pos => (1 + ‖x‖) ^ k * Real.exp (-c * ‖x‖ ^ 2)) := by
  have hg := (integrable_gauss_pos (β := c / 2) (by positivity)).const_mul
    (Real.exp (k ^ 2 / (2 * c)))
  refine hg.mono' ?_ ?_
  · exact (by fun_prop : Measurable fun x : Pos => (1 + ‖x‖) ^ k * Real.exp (-c * ‖x‖ ^ 2)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    set t := ‖x‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg x
    rw [Real.norm_of_nonneg (by positivity)]
    -- `(1+t)^k ≤ exp(k t)` and `k t - c t² ≤ k²/(2c) - (c/2) t²`
    have h1 : (1 + t) ^ k ≤ Real.exp (k * t) := by
      calc (1 + t) ^ k ≤ (Real.exp t) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp t]) k
        _ = Real.exp (k * t) := by rw [← Real.exp_natCast_mul]
    have h2 : k * t - c * t ^ 2 ≤ k ^ 2 / (2 * c) - c / 2 * t ^ 2 := by
      have hc' : 0 < 2 * c := by positivity
      have : (c / 2) * t ^ 2 - k * t + k ^ 2 / (2 * c) ≥ 0 := by
        have : (c / 2) * t ^ 2 - k * t + k ^ 2 / (2 * c) = (c / 2) * (t - k / c) ^ 2 := by
          field_simp
          ring
        rw [this]; positivity
      nlinarith
    have h3 : Real.exp (k * t) * Real.exp (-c * t ^ 2) ≤
        Real.exp (k ^ 2 / (2 * c)) * Real.exp (-(c / 2) * t ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc (1 + t) ^ k * Real.exp (-c * t ^ 2) ≤ Real.exp (k * t) * Real.exp (-c * t ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ Real.exp (k ^ 2 / (2 * c)) * Real.exp (-(c / 2) * t ^ 2) := h3
      _ = Real.exp (k ^ 2 / (2 * c)) * Real.exp (-(c / 2) * ‖x‖ ^ 2) := by rw [ht]

/-- `∫ exp(-β‖x‖²) dx = (π/β)^{3/2}` on `ℝ³`. -/
theorem integral_gauss_pos {β : ℝ} (hβ : 0 < β) :
    ∫ x : Pos, Real.exp (-β * ‖x‖ ^ 2) = (Real.pi / β) ^ ((3 : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hβ, finrank_euclideanSpace]
  simp

/-! ## The Gaussian kernel -/

/-- The first factor of `Γ_τ`: the centred Gaussian density of `a - τb/2`, covariance `στ³/6 · I`. -/
noncomputable def gamA (σ τ : ℝ) (x : Pos) : ℝ :=
  (2 * Real.pi * (σ * τ ^ 3 / 6)) ^ (-(3 : ℝ) / 2) * Real.exp (-(3 * ‖x‖ ^ 2 / (σ * τ ^ 3)))

/-- The second factor of `Γ_τ`: the centred Gaussian density of `b`, covariance `2στ · I`. -/
noncomputable def gamB (σ τ : ℝ) (y : Pos) : ℝ :=
  (4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2 / (4 * σ * τ)))

/-- The Gaussian density of `(a, b) = (√(2σ)∫_0^τ B_s ds, √(2σ) B_τ)` on `ℝ³ × ℝ³`, written as
`b ~ N(0, 2στ)` and `a - τ b/2 ~ N(0, στ³/6)` independent. -/
noncomputable def gam (σ τ : ℝ) (q : Pos × Pos) : ℝ :=
  (2 * Real.pi * (σ * τ ^ 3 / 6)) ^ (-(3 : ℝ) / 2) *
      Real.exp (-(3 * ‖q.1 - (τ / 2) • q.2‖ ^ 2 / (σ * τ ^ 3))) *
    ((4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) * Real.exp (-(‖q.2‖ ^ 2 / (4 * σ * τ))))

/-- `(τ ∇_a + ∇_b) Γ_τ`: the kernel of `S_τ ∇_v·` (vector valued). -/
noncomputable def gamD (σ τ : ℝ) (q : Pos × Pos) : Pos :=
  -(gam σ τ q) • ((3 / (σ * τ ^ 2)) • (q.1 - (τ / 2) • q.2) + (1 / (2 * σ * τ)) • q.2)

/-- `∇_a Γ_τ`: the kernel of `∇_x S_τ`. -/
noncomputable def gamX (σ τ : ℝ) (q : Pos × Pos) : Pos :=
  -(gam σ τ q) • ((6 / (σ * τ ^ 3)) • (q.1 - (τ / 2) • q.2))

/-- The factorisation `Γ_τ(a, b) = gamA σ τ (a - τb/2) · gamB σ τ b`. -/
theorem gam_eq (σ τ : ℝ) (q : Pos × Pos) :
    gam σ τ q = gamA σ τ (q.1 - (τ / 2) • q.2) * gamB σ τ q.2 := by
  unfold gam gamA gamB
  ring

theorem gamA_nonneg {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (x : Pos) : 0 ≤ gamA σ τ x := by
  unfold gamA
  positivity

theorem gamB_nonneg {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (y : Pos) : 0 ≤ gamB σ τ y := by
  unfold gamB
  positivity

/-- `Γ_τ ≥ 0` (G1). -/
theorem gam_nonneg (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) (q : Pos × Pos) : 0 ≤ gam σ τ q := by
  rw [gam_eq]
  exact mul_nonneg (gamA_nonneg hσ hτ _) (gamB_nonneg hσ hτ _)

/-- `X^{-3/2} X^{3/2} = 1` for `X > 0`. -/
theorem rpow_neg_three_halves_mul {X : ℝ} (hX : 0 < X) :
    X ^ (-(3 : ℝ) / 2) * X ^ ((3 : ℝ) / 2) = 1 := by
  rw [← Real.rpow_add hX]
  norm_num

theorem integrable_gamA {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) : Integrable (gamA σ τ) := by
  have hβ : 0 < 3 / (σ * τ ^ 3) := by positivity
  have := (integrable_gauss_pos hβ).const_mul
    ((2 * Real.pi * (σ * τ ^ 3 / 6)) ^ (-(3 : ℝ) / 2))
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  unfold gamA
  rw [show (-(3 * ‖x‖ ^ 2 / (σ * τ ^ 3))) = -(3 / (σ * τ ^ 3)) * ‖x‖ ^ 2 by ring]

theorem integrable_gamB {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) : Integrable (gamB σ τ) := by
  have hβ : 0 < 1 / (4 * σ * τ) := by positivity
  have := (integrable_gauss_pos hβ).const_mul ((4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2))
  refine this.congr (Filter.Eventually.of_forall fun y => ?_)
  unfold gamB
  rw [show (-(‖y‖ ^ 2 / (4 * σ * τ))) = -(1 / (4 * σ * τ)) * ‖y‖ ^ 2 by ring]

/-- The mass of the first factor is one. -/
theorem gamA_integral {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) : ∫ x, gamA σ τ x = 1 := by
  have hβ : 0 < 3 / (σ * τ ^ 3) := by positivity
  have hX : Real.pi / (3 / (σ * τ ^ 3)) = 2 * Real.pi * (σ * τ ^ 3 / 6) := by
    field_simp
    ring
  unfold gamA
  rw [integral_const_mul]
  have : ∫ x : Pos, Real.exp (-(3 * ‖x‖ ^ 2 / (σ * τ ^ 3))) =
      ∫ x : Pos, Real.exp (-(3 / (σ * τ ^ 3)) * ‖x‖ ^ 2) := by
    congr 1
    funext x
    congr 1
    ring
  rw [this, integral_gauss_pos hβ, hX]
  exact rpow_neg_three_halves_mul (by positivity)

/-- The mass of the second factor is one. -/
theorem gamB_integral {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) : ∫ y, gamB σ τ y = 1 := by
  have hβ : 0 < 1 / (4 * σ * τ) := by positivity
  have hX : Real.pi / (1 / (4 * σ * τ)) = 4 * Real.pi * σ * τ := by
    field_simp
  unfold gamB
  rw [integral_const_mul]
  have : ∫ y : Pos, Real.exp (-(‖y‖ ^ 2 / (4 * σ * τ))) =
      ∫ y : Pos, Real.exp (-(1 / (4 * σ * τ)) * ‖y‖ ^ 2) := by
    congr 1
    funext y
    congr 1
    ring
  rw [this, integral_gauss_pos hβ, hX]
  exact rpow_neg_three_halves_mul (by positivity)

/-! ## Product structure and Fubini -/

/-- A shifted product `(a, b) ↦ f₁(a - s b) f₂(b)` of integrable measurable functions is
integrable on `ℝ³ × ℝ³`. -/
theorem integrable_shift_prod {f₁ f₂ : Pos → ℝ} (hf₁ : Integrable f₁) (hf₁m : Measurable f₁)
    (hf₂ : Integrable f₂) (hf₂m : Measurable f₂) (s : Pos → Pos) (hs : Measurable s) :
    Integrable (fun q : Pos × Pos => f₁ (q.1 - s q.2) * f₂ q.2) (volume.prod volume) := by
  have hmeas : Measurable (fun q : Pos × Pos => f₁ (q.1 - s q.2) * f₂ q.2) :=
    (hf₁m.comp (measurable_fst.sub (hs.comp measurable_snd))).mul (hf₂m.comp measurable_snd)
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun b => ?_, ?_⟩
  · exact (hf₁.comp_sub_right (s b)).mul_const (f₂ b)
  · have hnorm : ∀ b : Pos, ∫ a : Pos, ‖f₁ (a - s b) * f₂ b‖ = (∫ a, ‖f₁ a‖) * ‖f₂ b‖ := by
      intro b
      simp only [norm_mul]
      rw [integral_mul_const, integral_sub_right_eq_self (fun a => ‖f₁ a‖) (s b)]
    simp_rw [hnorm]
    exact hf₂.norm.const_mul _

/-- Mass one of `Γ_τ` (G1). -/
theorem gam_integral (σ τ : ℝ) (hσ : 0 < σ) (hτ : 0 < τ) : ∫ q, gam σ τ q = 1 := by
  have hint : Integrable (fun q : Pos × Pos => gamA σ τ (q.1 - (τ / 2) • q.2) * gamB σ τ q.2)
      (volume.prod volume) :=
    integrable_shift_prod (integrable_gamA hσ hτ) (by unfold gamA; fun_prop)
      (integrable_gamB hσ hτ) (by unfold gamB; fun_prop) (fun b => (τ / 2) • b)
      (by fun_prop)
  simp_rw [gam_eq]
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint]
  have hin : ∀ y : Pos, ∫ x : Pos, gamA σ τ (x - (τ / 2) • y) * gamB σ τ y
      = (∫ x, gamA σ τ x) * gamB σ τ y := by
    intro y
    rw [integral_mul_const, integral_sub_right_eq_self (gamA σ τ) ((τ / 2) • y)]
  simp_rw [hin]
  rw [integral_const_mul, gamB_integral hσ hτ, gamA_integral hσ hτ]
  simp

/-! ## Product integrals and scaling -/

/-- Fubini for a shifted product: `∫ f₁(a - s b) f₂(b) = (∫ f₁)(∫ f₂)`. -/
theorem integral_shift_prod {f₁ f₂ : Pos → ℝ} (hf₁ : Integrable f₁) (hf₁m : Measurable f₁)
    (hf₂ : Integrable f₂) (hf₂m : Measurable f₂) (s : Pos → Pos) (hs : Measurable s) :
    ∫ q : Pos × Pos, f₁ (q.1 - s q.2) * f₂ q.2 = (∫ x, f₁ x) * ∫ y, f₂ y := by
  have hint := integrable_shift_prod hf₁ hf₁m hf₂ hf₂m s hs
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint]
  have hin : ∀ y : Pos, ∫ x : Pos, f₁ (x - s y) * f₂ y = (∫ x, f₁ x) * f₂ y := by
    intro y
    rw [integral_mul_const, integral_sub_right_eq_self f₁ (s y)]
  simp_rw [hin]
  rw [integral_const_mul]

/-- Scaling of the first factor: `gamA σ τ (τ^{3/2} y) = τ^{-9/2} gamA σ 1 y`. -/
theorem rpow_cube_neg {τ A : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A) :
    (τ ^ 3 * A) ^ (-(3 : ℝ) / 2) = τ ^ (-(9 : ℝ) / 2) * A ^ (-(3 : ℝ) / 2) := by
  rw [Real.mul_rpow (by positivity) hA]
  congr 1
  rw [← Real.rpow_natCast τ 3, ← Real.rpow_mul hτ.le]
  norm_num

theorem gamA_scale {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (y : Pos) :
    gamA σ τ ((τ ^ (3 / 2 : ℝ)) • y) = τ ^ (-(9 : ℝ) / 2) * gamA σ 1 y := by
  have hR2 : (τ ^ (3 / 2 : ℝ)) ^ 2 = τ ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
  have hnorm : ‖(τ ^ (3 / 2 : ℝ)) • y‖ ^ 2 = τ ^ 3 * ‖y‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hR2]
  have hbase : 2 * Real.pi * (σ * τ ^ 3 / 6) = τ ^ 3 * (2 * Real.pi * (σ * 1 ^ 3 / 6)) := by
    ring
  have hexp : Real.exp (-(3 * (τ ^ 3 * ‖y‖ ^ 2) / (σ * τ ^ 3))) =
      Real.exp (-(3 * ‖y‖ ^ 2 / (σ * 1 ^ 3))) := by
    congr 1
    field_simp
  unfold gamA
  rw [hnorm, hbase, rpow_cube_neg hτ (by positivity), hexp]
  ring

/-- Scaling of the second factor: `gamB σ τ (τ^{1/2} w) = τ^{-3/2} gamB σ 1 w`. -/
theorem gamB_scale {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (w : Pos) :
    gamB σ τ ((τ ^ (1 / 2 : ℝ)) • w) = τ ^ (-(3 : ℝ) / 2) * gamB σ 1 w := by
  have hR2 : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
  have hnorm : ‖(τ ^ (1 / 2 : ℝ)) • w‖ ^ 2 = τ * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hR2]
  have hbase : 4 * Real.pi * σ * τ = τ * (4 * Real.pi * σ * 1) := by ring
  have hexp : Real.exp (-(τ * ‖w‖ ^ 2 / (4 * σ * τ))) = Real.exp (-(‖w‖ ^ 2 / (4 * σ * 1))) := by
    congr 1
    field_simp
  unfold gamB
  rw [hnorm, hbase, Real.mul_rpow hτ.le (by positivity), hexp]
  ring

/-- The scaled integral of the first factor (no integrability needed). -/
theorem integral_gamA_scale (G : Pos → ℝ) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    ∫ x, G x * gamA σ τ x = ∫ y, G ((τ ^ (3 / 2 : ℝ)) • y) * gamA σ 1 y := by
  have key := Measure.integral_comp_smul (volume : Measure Pos) (fun x => G x * gamA σ τ x)
    (τ ^ (3 / 2 : ℝ))
  simp only [finrank_euclideanSpace, Fintype.card_fin] at key
  have hR3 : (τ ^ (3 / 2 : ℝ)) ^ 3 = τ ^ (9 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
  have hinv : |((τ ^ (3 / 2 : ℝ)) ^ 3)⁻¹| = τ ^ (-(9 : ℝ) / 2) := by
    rw [hR3, abs_of_pos (by positivity), ← Real.rpow_neg hτ.le]
    norm_num
  rw [hinv] at key
  have hL : ∫ y, G ((τ ^ (3 / 2 : ℝ)) • y) * gamA σ τ ((τ ^ (3 / 2 : ℝ)) • y)
      = τ ^ (-(9 : ℝ) / 2) * ∫ y, G ((τ ^ (3 / 2 : ℝ)) • y) * gamA σ 1 y := by
    rw [← integral_const_mul]
    congr 1
    funext y
    rw [gamA_scale hσ hτ y]
    ring
  have key3 : τ ^ (-(9 : ℝ) / 2) * ∫ y, G ((τ ^ (3 / 2 : ℝ)) • y) * gamA σ 1 y
      = τ ^ (-(9 : ℝ) / 2) * ∫ x, G x * gamA σ τ x := by
    rw [← hL]
    simpa only [smul_eq_mul] using key
  exact (mul_left_cancel₀ (Real.rpow_pos_of_pos hτ _).ne' key3).symm

/-- The scaled integral of the second factor (no integrability needed). -/
theorem integral_gamB_scale (G : Pos → ℝ) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    ∫ y, G y * gamB σ τ y = ∫ w, G ((τ ^ (1 / 2 : ℝ)) • w) * gamB σ 1 w := by
  have key := Measure.integral_comp_smul (volume : Measure Pos) (fun y => G y * gamB σ τ y)
    (τ ^ (1 / 2 : ℝ))
  simp only [finrank_euclideanSpace, Fintype.card_fin] at key
  have hR3 : (τ ^ (1 / 2 : ℝ)) ^ 3 = τ ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
  have hinv : |((τ ^ (1 / 2 : ℝ)) ^ 3)⁻¹| = τ ^ (-(3 : ℝ) / 2) := by
    rw [hR3, abs_of_pos (by positivity), ← Real.rpow_neg hτ.le]
    norm_num
  rw [hinv] at key
  have hL : ∫ w, G ((τ ^ (1 / 2 : ℝ)) • w) * gamB σ τ ((τ ^ (1 / 2 : ℝ)) • w)
      = τ ^ (-(3 : ℝ) / 2) * ∫ w, G ((τ ^ (1 / 2 : ℝ)) • w) * gamB σ 1 w := by
    rw [← integral_const_mul]
    congr 1
    funext w
    rw [gamB_scale hσ hτ w]
    ring
  have key3 : τ ^ (-(3 : ℝ) / 2) * ∫ w, G ((τ ^ (1 / 2 : ℝ)) • w) * gamB σ 1 w
      = τ ^ (-(3 : ℝ) / 2) * ∫ y, G y * gamB σ τ y := by
    rw [← hL]
    simpa only [smul_eq_mul] using key
  exact (mul_left_cancel₀ (Real.rpow_pos_of_pos hτ _).ne' key3).symm

/-! ## Scaled moments -/

/-- The moment weight of the first factor: `(‖x‖ / τ^{3/2})^m gamA σ τ x`. -/
noncomputable def momA (σ τ : ℝ) (m : ℕ) (x : Pos) : ℝ :=
  (‖x‖ / τ ^ (3 / 2 : ℝ)) ^ m * gamA σ τ x

/-- The moment weight of the second factor: `(‖y‖ / τ^{1/2})^n ⟨y⟩⁴ gamB σ τ y`. -/
noncomputable def momB (σ τ : ℝ) (n : ℕ) (y : Pos) : ℝ :=
  (‖y‖ / τ ^ (1 / 2 : ℝ)) ^ n * jb y ^ 4 * gamB σ τ y

theorem gamA_eq_gauss (σ τ : ℝ) (x : Pos) :
    gamA σ τ x = (2 * Real.pi * (σ * τ ^ 3 / 6)) ^ (-(3 : ℝ) / 2) *
      Real.exp (-(3 / (σ * τ ^ 3)) * ‖x‖ ^ 2) := by
  unfold gamA
  rw [show (-(3 * ‖x‖ ^ 2 / (σ * τ ^ 3))) = -(3 / (σ * τ ^ 3)) * ‖x‖ ^ 2 by ring]

theorem gamB_eq_gauss (σ τ : ℝ) (y : Pos) :
    gamB σ τ y = (4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2) *
      Real.exp (-(1 / (4 * σ * τ)) * ‖y‖ ^ 2) := by
  unfold gamB
  rw [show (-(‖y‖ ^ 2 / (4 * σ * τ))) = -(1 / (4 * σ * τ)) * ‖y‖ ^ 2 by ring]

/-- The moment weight of the first factor is integrable, uniformly in the power bookkeeping. -/
theorem integrable_momA {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (m : ℕ) :
    Integrable (momA σ τ m) := by
  have hβ : 0 < 3 / (σ * τ ^ 3) := by positivity
  have hint : Integrable (fun x : Pos => (1 + ‖x‖) ^ m * gamA σ τ x) :=
    by
      have := (gauss_mom_integrable hβ m).const_mul
        ((2 * Real.pi * (σ * τ ^ 3 / 6)) ^ (-(3 : ℝ) / 2))
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [gamA_eq_gauss]
      ring
  refine (hint.const_mul ((1 / τ ^ (3 / 2 : ℝ)) ^ m)).mono' ?_ ?_
  · exact (by unfold momA gamA; fun_prop : Measurable (momA σ τ m)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    have hg := gamA_nonneg hσ hτ x
    have hR : 0 < τ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hτ _
    have h1 : (‖x‖ / τ ^ (3 / 2 : ℝ)) ^ m ≤ (1 / τ ^ (3 / 2 : ℝ)) ^ m * (1 + ‖x‖) ^ m := by
      calc (‖x‖ / τ ^ (3 / 2 : ℝ)) ^ m = (1 / τ ^ (3 / 2 : ℝ)) ^ m * ‖x‖ ^ m := by
            rw [← mul_pow]; congr 1; ring
        _ ≤ (1 / τ ^ (3 / 2 : ℝ)) ^ m * (1 + ‖x‖) ^ m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) m)
              (by positivity)
    rw [momA, Real.norm_of_nonneg (mul_nonneg (by positivity) hg)]
    calc (‖x‖ / τ ^ (3 / 2 : ℝ)) ^ m * gamA σ τ x
        ≤ ((1 / τ ^ (3 / 2 : ℝ)) ^ m * (1 + ‖x‖) ^ m) * gamA σ τ x :=
          mul_le_mul_of_nonneg_right h1 hg
      _ = (1 / τ ^ (3 / 2 : ℝ)) ^ m * ((1 + ‖x‖) ^ m * gamA σ τ x) := by ring

/-- The moment weight of the second factor is integrable. -/
theorem integrable_momB {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) (n : ℕ) :
    Integrable (momB σ τ n) := by
  have hβ : 0 < 1 / (4 * σ * τ) := by positivity
  have hint : Integrable (fun y : Pos => (1 + ‖y‖) ^ (n + 4) * gamB σ τ y) :=
    by
      have := (gauss_mom_integrable hβ (n + 4)).const_mul
        ((4 * Real.pi * σ * τ) ^ (-(3 : ℝ) / 2))
      refine this.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only [gamB_eq_gauss]
      ring
  refine (hint.const_mul ((1 / τ ^ (1 / 2 : ℝ)) ^ n)).mono' ?_ ?_
  · have hm : Measurable (momB σ τ n) := by
      unfold momB gamB
      exact (((by fun_prop : Measurable fun y : Pos => (‖y‖ / τ ^ (1 / 2 : ℝ)) ^ n)).mul
        (measurable_jb.pow_const 4)).mul (by fun_prop)
    exact hm.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y => ?_
    have hg := gamB_nonneg hσ hτ y
    have hR : 0 < τ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hτ _
    have h1 : (‖y‖ / τ ^ (1 / 2 : ℝ)) ^ n ≤ (1 / τ ^ (1 / 2 : ℝ)) ^ n * (1 + ‖y‖) ^ n := by
      calc (‖y‖ / τ ^ (1 / 2 : ℝ)) ^ n = (1 / τ ^ (1 / 2 : ℝ)) ^ n * ‖y‖ ^ n := by
            rw [← mul_pow]; congr 1; ring
        _ ≤ (1 / τ ^ (1 / 2 : ℝ)) ^ n * (1 + ‖y‖) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by linarith) n)
              (by positivity)
    have h2 : jb y ^ 4 ≤ (1 + ‖y‖) ^ 4 := by
      have hj : jb y ^ 2 = 1 + ‖y‖ ^ 2 := jb_sq y
      have hsq : 1 + ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
      have : jb y ^ 4 = (1 + ‖y‖ ^ 2) ^ 2 := by rw [← hj]; ring
      rw [this]
      exact pow_le_pow_left₀ (by positivity) hsq 2 |>.trans (le_of_eq (by ring))
    rw [momB, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hg)]
    calc (‖y‖ / τ ^ (1 / 2 : ℝ)) ^ n * jb y ^ 4 * gamB σ τ y
        ≤ ((1 / τ ^ (1 / 2 : ℝ)) ^ n * (1 + ‖y‖) ^ n) * (1 + ‖y‖) ^ 4 * gamB σ τ y := by
          apply mul_le_mul_of_nonneg_right _ hg
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (1 / τ ^ (1 / 2 : ℝ)) ^ n * ((1 + ‖y‖) ^ (n + 4) * gamB σ τ y) := by
          rw [pow_add]; ring

/-- `⟨v⟩⁴ = (1 + ‖v‖²)²`. -/
theorem jb_pow_four (v : Pos) : jb v ^ 4 = (1 + ‖v‖ ^ 2) ^ 2 := by
  rw [← jb_sq v]
  ring

/-- **Scaled Gaussian moments (G2).** For `τ ∈ (0, 1]` and all `m, n`, the weighted integrand
`(‖a - τb/2‖/τ^{3/2})^m (‖b‖/τ^{1/2})^n ⟨b⟩⁴ Γ_τ(a, b)` is integrable and its integral is bounded
uniformly in `τ`. -/
theorem gam_moments (σ : ℝ) (hσ : 0 < σ) (m n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
    Integrable (fun q : Pos × Pos => (‖q.1 - (τ / 2) • q.2‖ / τ ^ (3 / 2 : ℝ)) ^ m
        * (‖q.2‖ / τ ^ (1 / 2 : ℝ)) ^ n * jb q.2 ^ 4 * gam σ τ q) ∧
    ∫ q, (‖q.1 - (τ / 2) • q.2‖ / τ ^ (3 / 2 : ℝ)) ^ m * (‖q.2‖ / τ ^ (1 / 2 : ℝ)) ^ n
        * jb q.2 ^ 4 * gam σ τ q ≤ C := by
  have hM1 : 0 ≤ ∫ y : Pos, ‖y‖ ^ m * gamA σ 1 y :=
    integral_nonneg fun y => mul_nonneg (by positivity) (gamA_nonneg hσ one_pos y)
  have hM2 : 0 ≤ ∫ w : Pos, momB σ 1 n w :=
    integral_nonneg fun w => by
      unfold momB
      exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (gamB_nonneg hσ one_pos w)
  refine ⟨(∫ y : Pos, ‖y‖ ^ m * gamA σ 1 y) * ∫ w : Pos, momB σ 1 n w,
    mul_nonneg hM1 hM2, fun τ hτ => ?_⟩
  have hτ0 : 0 < τ := hτ.1
  have hfac : ∀ q : Pos × Pos, (‖q.1 - (τ / 2) • q.2‖ / τ ^ (3 / 2 : ℝ)) ^ m
        * (‖q.2‖ / τ ^ (1 / 2 : ℝ)) ^ n * jb q.2 ^ 4 * gam σ τ q
      = momA σ τ m (q.1 - (τ / 2) • q.2) * momB σ τ n q.2 := by
    intro q
    unfold momA momB
    rw [gam_eq]
    ring
  have hmA : Measurable (momA σ τ m) := by
    unfold momA gamA
    fun_prop
  have hmB : Measurable (momB σ τ n) := by
    unfold momB gamB
    exact (((by fun_prop : Measurable fun y : Pos => (‖y‖ / τ ^ (1 / 2 : ℝ)) ^ n)).mul
      (measurable_jb.pow_const 4)).mul (by fun_prop)
  have hint : Integrable (fun q : Pos × Pos => momA σ τ m (q.1 - (τ / 2) • q.2) * momB σ τ n q.2)
      (volume.prod volume) :=
    integrable_shift_prod (integrable_momA hσ hτ0 m) hmA (integrable_momB hσ hτ0 n) hmB
      (fun b => (τ / 2) • b) (by fun_prop)
  have hprod : ∫ q : Pos × Pos, (‖q.1 - (τ / 2) • q.2‖ / τ ^ (3 / 2 : ℝ)) ^ m
        * (‖q.2‖ / τ ^ (1 / 2 : ℝ)) ^ n * jb q.2 ^ 4 * gam σ τ q
      = (∫ x, momA σ τ m x) * ∫ y, momB σ τ n y := by
    simp only [hfac]
    exact integral_shift_prod (integrable_momA hσ hτ0 m) hmA (integrable_momB hσ hτ0 n) hmB
      (fun b => (τ / 2) • b) (by fun_prop)
  refine ⟨?_, ?_⟩
  · simp only [hfac]
    exact hint
  · rw [hprod]
    have hA : ∫ x, momA σ τ m x = ∫ y : Pos, ‖y‖ ^ m * gamA σ 1 y := by
      have h := integral_gamA_scale (fun x => (‖x‖ / τ ^ (3 / 2 : ℝ)) ^ m) hσ hτ0
      unfold momA
      rw [h]
      congr 1
      funext y
      have hR : 0 < τ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hτ0 _
      congr 1
      rw [norm_smul, Real.norm_of_nonneg hR.le]
      field_simp
    have hB : ∫ y, momB σ τ n y ≤ ∫ w : Pos, momB σ 1 n w := by
      have h := integral_gamB_scale (fun y => (‖y‖ / τ ^ (1 / 2 : ℝ)) ^ n * jb y ^ 4) hσ hτ0
      have hunf : ∀ y, momB σ τ n y = (‖y‖ / τ ^ (1 / 2 : ℝ)) ^ n * jb y ^ 4 * gamB σ τ y :=
        fun y => rfl
      simp_rw [hunf]
      rw [h]
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun w => by
          have := gamB_nonneg hσ one_pos w
          have h1 : 0 ≤ (‖(τ ^ (1 / 2 : ℝ)) • w‖ / τ ^ (1 / 2 : ℝ)) ^ n := by positivity
          have h2 : 0 ≤ jb ((τ ^ (1 / 2 : ℝ)) • w) ^ 4 := by positivity
          exact mul_nonneg (mul_nonneg h1 h2) this
      · exact (integrable_momB hσ one_pos n)
      · refine Filter.Eventually.of_forall fun w => ?_
        have hR : 0 < τ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hτ0 _
        have hR2 : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]
          norm_num
        have hnorm : ‖(τ ^ (1 / 2 : ℝ)) • w‖ = τ ^ (1 / 2 : ℝ) * ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg hR.le]
        have hA' : (‖(τ ^ (1 / 2 : ℝ)) • w‖ / τ ^ (1 / 2 : ℝ)) ^ n = ‖w‖ ^ n := by
          rw [hnorm]
          field_simp
        have hJ : jb ((τ ^ (1 / 2 : ℝ)) • w) ^ 4 ≤ jb w ^ 4 := by
          rw [jb_pow_four, jb_pow_four, hnorm]
          have hτle : τ ≤ 1 := hτ.2
          have : (τ ^ (1 / 2 : ℝ) * ‖w‖) ^ 2 = τ * ‖w‖ ^ 2 := by
            rw [mul_pow, hR2]
          rw [this]
          have hw : 0 ≤ ‖w‖ ^ 2 := by positivity
          apply pow_le_pow_left₀ (by positivity)
          nlinarith
        have hg := gamB_nonneg hσ one_pos w
        unfold momB
        beta_reduce
        rw [Real.one_rpow, div_one, hA']
        have hgn : 0 ≤ ‖w‖ ^ n := by positivity
        have hjn : 0 ≤ jb ((τ ^ (1 / 2 : ℝ)) • w) ^ 4 := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ hgn) hg
    have hM := mul_le_mul_of_nonneg_left hB hM1
    rw [hA]
    exact hM

end VPFPChaos
