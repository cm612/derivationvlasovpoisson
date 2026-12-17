module

public import CoulombCutoff.Short.S4Average.WeightDerivAux2
public import CoulombCutoff.Short.S4Average.ActiveAux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Derivative of the weights: the quantitative bound

Auxiliary to `WeightDeriv.lean`; realises the estimate of rev4 L636-645 (node A.S4.14) for the
derivative of the row sum `∑_{k≠i} H_{ik}` along the particle flow: "translation and integration
by parts in `I` cost `O(I/τ)` up to exponentially small endpoint terms, differentiating in velocity
costs at most `C τ log²N / r₀` times `I`, the spatial term in `H` has logarithmic gradient
`≤ C/m`; by `eq:force`".

* `abs_integral_exp_mul_deriv_le`: integration by parts against `e^{-|σ|/τ}` on `[-W, W]`
  (split at `0`): `|∫ e^{-|σ|/τ} g'| ≤ M e^{-W/τ} + τ⁻¹ ∫ e^{-|σ|/τ} g` for `0 ≤ g ≤ M`;
* `AvgCtx.abs_IintDeriv_le`: `|∂I| ≤ κ₀ e^{-W/τ} + (τ⁻¹ + (3/(2r₀)) W e^{(1+K)W} (|δ₁| + |δ₂|)) I`,
  where `δ_j` is the velocity defect `Ẏ_j - V(t, Y_j)` (time translation = the `σ`-derivative of the
  kernel along the pair of characteristics; velocity variation through the position bound
  `|∇φ_{t+σ,t}(0, w)|_x ≤ |σ| e^{(1+K)|σ|} |w|`);
* `AvgCtx.abs_HvisitDeriv_le`: `|∂H| ≤ E₀ + (L + 4 |v₁ - v₂|/m) H`.

Differs from the paper: the endpoint terms are bounded by `κ₀ e^{-log²N}` with
`κ₀ = r₀²(r₀²)^{-3/2} = r₀⁻¹` (the kernel is not `≤ 1`), still `o(N⁻¹)`.

* `AvgCtx.abs_rowDeriv_le`: the row sum, with `|ΔF_k| ≤ F`, `|v_k| ≤ V`;
* `rowDeriv_arith`: comparison with `C_A log²N D₀ (τ⁻¹ + τ p M/r₀ + p/m)`.

Main declarations: `abs_integral_exp_mul_deriv_le`, `AvgCtx.abs_IintDeriv_le`,
`AvgCtx.abs_HvisitDeriv_le`, `AvgCtx.abs_rowDeriv_le`, `AvgCtx.hasDerivAt_rowH_flow_of_char`,
`rowDeriv_arith`.
-/

@[expose] public section

namespace CoulombCutoff

open Set Filter Topology MeasureTheory

/-- **Integration by parts against `e^{-|σ|/τ}`** on `[-W, W]`, split at `0`:
`|∫_{-W}^{W} e^{-|σ|/τ} g'| ≤ M e^{-W/τ} + τ⁻¹ ∫_{-W}^{W} e^{-|σ|/τ} g` for `0 ≤ g ≤ M`. -/
theorem abs_integral_exp_mul_deriv_le {g g' : ℝ → ℝ} {τ W M : ℝ} (hτ : 0 < τ) (hW : 0 ≤ W)
    (hg : ∀ σ ∈ Icc (-W) W, HasDerivAt g (g' σ) σ) (hg' : ContinuousOn g' (Icc (-W) W))
    (h0 : ∀ σ ∈ Icc (-W) W, 0 ≤ g σ) (hM : ∀ σ ∈ Icc (-W) W, g σ ≤ M) :
    |∫ σ in (-W)..W, Real.exp (-|σ| / τ) * g' σ| ≤
      M * Real.exp (-W / τ) + τ⁻¹ * ∫ σ in (-W)..W, Real.exp (-|σ| / τ) * g σ := by
  have hgc : ContinuousOn g (Icc (-W) W) := fun σ hσ => (hg σ hσ).continuousAt.continuousWithinAt
  have hwc : Continuous fun σ : ℝ => Real.exp (-|σ| / τ) :=
    Real.continuous_exp.comp ((continuous_id.abs.neg).div_const _)
  have hsub₁ : uIcc (-W) 0 ⊆ Icc (-W) W := by
    rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl hW
  have hsub₂ : uIcc 0 W ⊆ Icc (-W) W := by
    rw [uIcc_of_le hW]; exact Icc_subset_Icc (by linarith) le_rfl
  have hint : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc (-W) W) →
      IntervalIntegrable h volume (-W) 0 ∧ IntervalIntegrable h volume 0 W := fun hh =>
    ⟨(hh.mono hsub₁).intervalIntegrable, (hh.mono hsub₂).intervalIntegrable⟩
  have hwg' : ContinuousOn (fun σ => Real.exp (-|σ| / τ) * g' σ) (Icc (-W) W) :=
    hwc.continuousOn.mul hg'
  have hwg : ContinuousOn (fun σ => Real.exp (-|σ| / τ) * g σ) (Icc (-W) W) :=
    hwc.continuousOn.mul hgc
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint hwg').1 (hint hwg').2,
    ← intervalIntegral.integral_add_adjacent_intervals (hint hwg).1 (hint hwg).2]
  -- the right half
  have hR : ∫ σ in (0 : ℝ)..W, Real.exp (-|σ| / τ) * g' σ =
      Real.exp (-W / τ) * g W - g 0 + τ⁻¹ * ∫ σ in (0 : ℝ)..W, Real.exp (-|σ| / τ) * g σ := by
    have e1 : ∫ σ in (0 : ℝ)..W, Real.exp (-|σ| / τ) * g' σ =
        ∫ σ in (0 : ℝ)..W, Real.exp (-σ / τ) * g' σ := by
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      rw [uIcc_of_le hW] at hσ; simp only [abs_of_nonneg hσ.1]
    have e2 : ∫ σ in (0 : ℝ)..W, Real.exp (-|σ| / τ) * g σ =
        ∫ σ in (0 : ℝ)..W, Real.exp (-σ / τ) * g σ := by
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      rw [uIcc_of_le hW] at hσ; simp only [abs_of_nonneg hσ.1]
    have hu : ∀ σ ∈ uIcc 0 W, HasDerivAt (fun σ => Real.exp (-σ / τ))
        (Real.exp (-σ / τ) * (-1 / τ)) σ := fun σ _ => by
      have := ((hasDerivAt_neg σ).div_const τ).exp
      simpa using this
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
      (fun σ hσ => hg σ (hsub₂ hσ))
      ((by fun_prop : Continuous fun σ : ℝ => Real.exp (-σ / τ) * (-1 / τ)).intervalIntegrable _ _)
      ((hg'.mono hsub₂).intervalIntegrable)
    rw [e1, e2, hibp]
    have e3 : ∫ σ in (0 : ℝ)..W, Real.exp (-σ / τ) * (-1 / τ) * g σ =
        -(τ⁻¹ * ∫ σ in (0 : ℝ)..W, Real.exp (-σ / τ) * g σ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun σ _ => ?_
      ring
    rw [e3]; simp only [neg_zero, zero_div, Real.exp_zero, one_mul]; ring
  -- the left half
  have hL : ∫ σ in (-W)..0, Real.exp (-|σ| / τ) * g' σ =
      g 0 - Real.exp (-W / τ) * g (-W) - τ⁻¹ * ∫ σ in (-W)..0, Real.exp (-|σ| / τ) * g σ := by
    have e1 : ∫ σ in (-W)..0, Real.exp (-|σ| / τ) * g' σ =
        ∫ σ in (-W)..0, Real.exp (σ / τ) * g' σ := by
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      rw [uIcc_of_le (by linarith)] at hσ; simp only [abs_of_nonpos hσ.2, neg_neg]
    have e2 : ∫ σ in (-W)..0, Real.exp (-|σ| / τ) * g σ =
        ∫ σ in (-W)..0, Real.exp (σ / τ) * g σ := by
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      rw [uIcc_of_le (by linarith)] at hσ; simp only [abs_of_nonpos hσ.2, neg_neg]
    have hu : ∀ σ ∈ uIcc (-W) 0, HasDerivAt (fun σ => Real.exp (σ / τ))
        (Real.exp (σ / τ) * (1 / τ)) σ := fun σ _ => by
      have := ((hasDerivAt_id σ).div_const τ).exp
      simpa using this
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
      (fun σ hσ => hg σ (hsub₁ hσ))
      ((by fun_prop : Continuous fun σ : ℝ => Real.exp (σ / τ) * (1 / τ)).intervalIntegrable _ _)
      ((hg'.mono hsub₁).intervalIntegrable)
    rw [e1, e2, hibp]
    have e3 : ∫ σ in (-W)..0, Real.exp (σ / τ) * (1 / τ) * g σ =
        τ⁻¹ * ∫ σ in (-W)..0, Real.exp (σ / τ) * g σ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun σ _ => ?_
      ring
    rw [e3]; simp only [zero_div, Real.exp_zero, one_mul, neg_div]
  rw [hL, hR]
  have hJ₁ : 0 ≤ ∫ σ in (-W)..0, Real.exp (-|σ| / τ) * g σ :=
    intervalIntegral.integral_nonneg (by linarith) fun σ hσ =>
      mul_nonneg (Real.exp_pos _).le (h0 σ ⟨hσ.1, by linarith [hσ.2]⟩)
  have hJ₂ : 0 ≤ ∫ σ in (0 : ℝ)..W, Real.exp (-|σ| / τ) * g σ :=
    intervalIntegral.integral_nonneg hW fun σ hσ =>
      mul_nonneg (Real.exp_pos _).le (h0 σ ⟨by linarith [hσ.1], hσ.2⟩)
  have hgW := h0 W ⟨by linarith, le_rfl⟩
  have hgW' := hM W ⟨by linarith, le_rfl⟩
  have hgm := h0 (-W) ⟨le_rfl, by linarith⟩
  have hgm' := hM (-W) ⟨le_rfl, by linarith⟩
  have he := (Real.exp_pos (-W / τ)).le
  have hτi : 0 < τ⁻¹ := inv_pos.2 hτ
  have e : g 0 - Real.exp (-W / τ) * g (-W) - τ⁻¹ * (∫ σ in (-W)..0, Real.exp (-|σ| / τ) * g σ) +
      (Real.exp (-W / τ) * g W - g 0 + τ⁻¹ * ∫ σ in (0 : ℝ)..W, Real.exp (-|σ| / τ) * g σ) =
      Real.exp (-W / τ) * (g W - g (-W)) + τ⁻¹ * ((∫ σ in (0 : ℝ)..W, Real.exp (-|σ| / τ) * g σ) -
        ∫ σ in (-W)..0, Real.exp (-|σ| / τ) * g σ) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg he, abs_of_pos hτi]
  have h1 : |g W - g (-W)| ≤ M := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have h2 : |(∫ σ in (0 : ℝ)..W, Real.exp (-|σ| / τ) * g σ) -
      ∫ σ in (-W)..0, Real.exp (-|σ| / τ) * g σ| ≤
      (∫ σ in (-W)..0, Real.exp (-|σ| / τ) * g σ) +
        ∫ σ in (0 : ℝ)..W, Real.exp (-|σ| / τ) * g σ :=
    abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have h3 := mul_le_mul_of_nonneg_left h1 he
  have h4 := mul_le_mul_of_nonneg_left h2 hτi.le
  linarith

/-- The kernel `r² (r² + |R|²)^{-3/2}` is at most its value `r²(r²)^{-3/2}` at `R = 0`. -/
theorem kernel_le_kernel_zero {r : ℝ} (hr : 0 < r) (R : Pos) :
    r ^ 2 / (r ^ 2 + ‖R‖ ^ 2) ^ (3 / 2 : ℝ) ≤ r ^ 2 / (r ^ 2) ^ (3 / 2 : ℝ) := by
  have h1 : (r ^ 2) ^ (3 / 2 : ℝ) ≤ (r ^ 2 + ‖R‖ ^ 2) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_right (by positivity)) (by norm_num)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1

/-- `r² (r²)^{-3/2} = r⁻¹`. -/
theorem kernel_zero_eq {r : ℝ} (hr : 0 < r) : r ^ 2 / (r ^ 2) ^ (3 / 2 : ℝ) = r⁻¹ := by
  rw [show (r ^ 2) ^ (3 / 2 : ℝ) = r ^ 3 by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]; norm_num]
  field_simp

/-- `kernD` along continuous curves is continuous on a set. -/
theorem continuousOn_kernD_comp {r : ℝ} (hr : 0 < r) {R R' : ℝ → Pos} {S : Set ℝ}
    (hR : ContinuousOn R S) (hR' : ContinuousOn R' S) :
    ContinuousOn (fun x => kernD r (R x) (R' x)) S := by
  have h := (continuous_kernD hr).comp_continuousOn (hR.prodMk hR')
  exact h

/-- The path `σ ↦ φ_{t+σ,t}(y)` is continuous. -/
theorem AvgCtx.continuous_pathAt_of_char {c : AvgCtx} (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) (t : ℝ) (y : Phase) :
    Continuous fun σ => c.pathAt t σ y :=
  (hφ.continuous_aux hf).comp
    ((continuous_const.add continuous_id).prodMk (continuous_const.prodMk continuous_const))

/-- **Time translation**: `d/dσ` of the window kernel along the pair of characteristics is
`kernD(R_σ, Ṙ_σ)`, `Ṙ_σ` the relative velocity. -/
theorem AvgCtx.hasDerivAt_kernel_relPos {c : AvgCtx} (hφ : IsVlasovCharacteristic c.ω c.f c.φ)
    {r : ℝ} (hr : 0 < r) (t : ℝ) (y₁ y₂ : Phase) (σ : ℝ) :
    HasDerivAt (fun σ => r ^ 2 / (r ^ 2 + ‖c.relPos t σ y₁ y₂‖ ^ 2) ^ (3 / 2 : ℝ))
      (kernD r (c.relPos t σ y₁ y₂) (c.relVel t σ y₁ y₂)) σ := by
  have hp : ∀ y : Phase, HasDerivAt (fun σ => (c.pathAt t σ y).1) (c.pathAt t σ y).2 σ := by
    intro y
    have h1 : HasDerivAt (fun σ => c.φ (t + σ) t y)
        ((c.φ (t + σ) t y).2, selfField c.ω c.f (t + σ) (c.φ (t + σ) t y).1) σ :=
      HasDerivAt.comp_const_add t σ (hφ.deriv t y (t + σ))
    exact HasFDerivAt.comp_hasDerivAt (l := Prod.fst) (l' := ContinuousLinearMap.fst ℝ Pos Pos) σ
      hasFDerivAt_fst h1
  exact hasDerivAt_kernel_comp hr ((hp y₁).sub (hp y₂))

/-- `I` as the integral of `e^{-|σ|/τ}` times the kernel. -/
theorem AvgCtx.Iint_eq_integral_mul (c : AvgCtx) (N : ℕ) (t : ℝ) (y₁ y₂ : Phase) :
    c.Iint N t y₁ y₂ = ∫ σ in (-(tauScale N * Real.log N ^ 2))..(tauScale N * Real.log N ^ 2),
      Real.exp (-|σ| / tauScale N) *
        (r0Scale N ^ 2 / (r0Scale N ^ 2 + ‖c.relPos t σ y₁ y₂‖ ^ 2) ^ (3 / 2 : ℝ)) :=
  intervalIntegral.integral_congr fun _ _ => mul_div_assoc _ _ _

/-- **Bound on `∂I`** (rev4 L636-641): with `W = τ log²N`, a window `[t - W, t + W] ⊆ [a, b]` on
which `‖∇E‖ ≤ K`, and velocity defects `y_j' - V(t, y_j) = (0, d_j)`,
`|∂I| ≤ r₀⁻¹ e^{-log²N} + (τ⁻¹ + (3/(2r₀)) W e^{(1+K)W} (|d₁| + |d₂|)) I`. -/
theorem AvgCtx.abs_IintDeriv_le {c : AvgCtx} (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) {N : ℕ} (hN : 1 ≤ N) {a b K t : ℝ}
    (hK : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (selfField c.ω c.f τ) x‖ ≤ K)
    (ha : a ≤ t - tauScale N * Real.log N ^ 2) (hb : t + tauScale N * Real.log N ^ 2 ≤ b)
    {y₁ y₂ y₁' y₂' : Phase} {d₁ d₂ : Pos}
    (hd₁ : y₁' - vlasovField (selfField c.ω c.f) t y₁ = (0, d₁))
    (hd₂ : y₂' - vlasovField (selfField c.ω c.f) t y₂ = (0, d₂)) :
    |c.IintDeriv N t y₁ y₂ y₁' y₂'| ≤ (r0Scale N)⁻¹ * Real.exp (-(Real.log N ^ 2)) +
      ((tauScale N)⁻¹ + 3 / (2 * r0Scale N) * (tauScale N * Real.log N ^ 2) *
        Real.exp ((1 + K) * (tauScale N * Real.log N ^ 2)) * (‖d₁‖ + ‖d₂‖)) *
        c.Iint N t y₁ y₂ := by
  have hτ0 := tauScale_pos hN
  have hr0 := r0Scale_pos hN
  obtain ⟨W, hW⟩ : ∃ W, W = tauScale N * Real.log N ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hab : a ≤ b := by linarith
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK a ⟨le_rfl, hab⟩ 0)
  obtain ⟨hC1, hxb⟩ := charC1Data_of_fderiv_bound hf hφ hab hK (‖y₁‖ + ‖y₂‖ + 1)
  have ht : t ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hσab : ∀ σ ∈ Icc (-W) W, t + σ ∈ Icc a b := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  rw [AvgCtx.Iint_eq_integral_mul, AvgCtx.IintDeriv, ← hW]
  -- the pieces of the integrand
  have hwc : Continuous fun σ : ℝ => Real.exp (-|σ| / tauScale N) :=
    Real.continuous_exp.comp ((continuous_id.abs.neg).div_const _)
  have hRc : Continuous fun σ => c.relPos t σ y₁ y₂ :=
    (continuous_fst.comp (c.continuous_pathAt_of_char hf hφ t y₁)).sub
      (continuous_fst.comp (c.continuous_pathAt_of_char hf hφ t y₂))
  have hVc : Continuous fun σ => c.relVel t σ y₁ y₂ :=
    (continuous_snd.comp (c.continuous_pathAt_of_char hf hφ t y₁)).sub
      (continuous_snd.comp (c.continuous_pathAt_of_char hf hφ t y₂))
  have hg'c : Continuous fun σ => kernD (r0Scale N) (c.relPos t σ y₁ y₂) (c.relVel t σ y₁ y₂) :=
    continuousOn_univ.1
      (continuousOn_kernD_comp hr0 hRc.continuousOn hVc.continuousOn)
  have hDc : ∀ (y : Phase) (d : Pos), ‖y‖ < ‖y₁‖ + ‖y₂‖ + 1 →
      ContinuousOn (fun σ => (fderiv ℝ (c.φ (t + σ) t) y (0, d)).1) (Icc (-W) W) := by
    intro y d hy
    have h1 : ContinuousOn (fun σ => fderiv ℝ (c.φ (t + σ) t) y) (Icc (-W) W) :=
      (hC1.continuousOn t ht y hy).comp (continuousOn_const.add continuousOn_id) hσab
    exact continuous_fst.comp_continuousOn (h1.clm_apply continuousOn_const)
  have hy₁ : ‖y₁‖ < ‖y₁‖ + ‖y₂‖ + 1 := by linarith [norm_nonneg y₂]
  have hy₂ : ‖y₂‖ < ‖y₁‖ + ‖y₂‖ + 1 := by linarith [norm_nonneg y₁]
  have hδc : ContinuousOn (fun σ => Real.exp (-|σ| / tauScale N) * kernD (r0Scale N)
      (c.relPos t σ y₁ y₂) ((fderiv ℝ (c.φ (t + σ) t) y₁ (0, d₁)).1 -
        (fderiv ℝ (c.φ (t + σ) t) y₂ (0, d₂)).1)) (Icc (-W) W) := by
    refine hwc.continuousOn.mul ?_
    exact continuousOn_kernD_comp hr0 hRc.continuousOn ((hDc y₁ d₁ hy₁).sub (hDc y₂ d₂ hy₂))
  -- splitting the integrand
  have hsplit : ∀ σ, Real.exp (-|σ| / tauScale N) * kernD (r0Scale N) (c.relPos t σ y₁ y₂)
      ((c.pathDeriv t (t + σ) y₁ y₁').1 - (c.pathDeriv t (t + σ) y₂ y₂').1) =
      Real.exp (-|σ| / tauScale N) * kernD (r0Scale N) (c.relPos t σ y₁ y₂)
        (c.relVel t σ y₁ y₂) +
      Real.exp (-|σ| / tauScale N) * kernD (r0Scale N) (c.relPos t σ y₁ y₂)
        ((fderiv ℝ (c.φ (t + σ) t) y₁ (0, d₁)).1 - (fderiv ℝ (c.φ (t + σ) t) y₂ (0, d₂)).1) := by
    intro σ
    have e : (c.pathDeriv t (t + σ) y₁ y₁').1 - (c.pathDeriv t (t + σ) y₂ y₂').1 =
        c.relVel t σ y₁ y₂ + ((fderiv ℝ (c.φ (t + σ) t) y₁ (0, d₁)).1 -
          (fderiv ℝ (c.φ (t + σ) t) y₂ (0, d₂)).1) := by
      rw [AvgCtx.pathDeriv, AvgCtx.pathDeriv, hd₁, hd₂]
      simp only [Prod.fst_add, vlasovField, AvgCtx.relVel, AvgCtx.pathAt]
      abel
    rw [e, kernD_add, mul_add]
  have hint₁ : IntervalIntegrable (fun σ => Real.exp (-|σ| / tauScale N) * kernD (r0Scale N)
      (c.relPos t σ y₁ y₂) (c.relVel t σ y₁ y₂)) volume (-W) W :=
    (hwc.mul hg'c).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable (fun σ => Real.exp (-|σ| / tauScale N) * kernD (r0Scale N)
      (c.relPos t σ y₁ y₂) ((fderiv ℝ (c.φ (t + σ) t) y₁ (0, d₁)).1 -
        (fderiv ℝ (c.φ (t + σ) t) y₂ (0, d₂)).1)) volume (-W) W := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by linarith)]; exact hδc
  rw [intervalIntegral.integral_congr (fun σ _ => hsplit σ), intervalIntegral.integral_add hint₁ hint₂]
  -- the time-translation part: integration by parts
  have hIBP := abs_integral_exp_mul_deriv_le (g := fun σ => r0Scale N ^ 2 /
      (r0Scale N ^ 2 + ‖c.relPos t σ y₁ y₂‖ ^ 2) ^ (3 / 2 : ℝ))
    (M := r0Scale N ^ 2 / (r0Scale N ^ 2) ^ (3 / 2 : ℝ)) hτ0 hW0
    (fun σ _ => c.hasDerivAt_kernel_relPos hφ hr0 t y₁ y₂ σ) hg'c.continuousOn
    (fun σ _ => by positivity) (fun σ _ => kernel_le_kernel_zero hr0 _)
  rw [kernel_zero_eq hr0, hW, neg_div, mul_div_cancel_left₀ _ hτ0.ne', ← hW] at hIBP
  -- the velocity part
  obtain ⟨L, hL⟩ : ∃ L, L = W * Real.exp ((1 + K) * W) * (‖d₁‖ + ‖d₂‖) := ⟨_, rfl⟩
  have hδ : ∀ σ ∈ Icc (-W) W, ‖(fderiv ℝ (c.φ (t + σ) t) y₁ (0, d₁)).1 -
      (fderiv ℝ (c.φ (t + σ) t) y₂ (0, d₂)).1‖ ≤ L := by
    intro σ hσ
    have hs : |t + σ - t| ≤ W := by rw [add_sub_cancel_left, abs_le]; exact hσ
    have he : |t + σ - t| * Real.exp ((1 + K) * |t + σ - t|) ≤ W * Real.exp ((1 + K) * W) :=
      mul_le_mul hs (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs (by linarith)))
        (Real.exp_pos _).le hW0
    have h1 := hxb (t + σ) (hσab σ hσ) t ht y₁ d₁
    have h2 := hxb (t + σ) (hσab σ hσ) t ht y₂ d₂
    have h1' := mul_le_mul_of_nonneg_right he (norm_nonneg d₁)
    have h2' := mul_le_mul_of_nonneg_right he (norm_nonneg d₂)
    rw [hL]
    calc _ ≤ ‖(fderiv ℝ (c.φ (t + σ) t) y₁ (0, d₁)).1‖ + ‖(fderiv ℝ (c.φ (t + σ) t) y₂ (0, d₂)).1‖ :=
          norm_sub_le _ _
      _ ≤ _ := by nlinarith
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hvel : |∫ σ in (-W)..W, Real.exp (-|σ| / tauScale N) * kernD (r0Scale N)
      (c.relPos t σ y₁ y₂) ((fderiv ℝ (c.φ (t + σ) t) y₁ (0, d₁)).1 -
        (fderiv ℝ (c.φ (t + σ) t) y₂ (0, d₂)).1)| ≤
      3 / (2 * r0Scale N) * L * ∫ σ in (-W)..W, Real.exp (-|σ| / tauScale N) *
        (r0Scale N ^ 2 / (r0Scale N ^ 2 + ‖c.relPos t σ y₁ y₂‖ ^ 2) ^ (3 / 2 : ℝ)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun σ hσ => ?_
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (by linarith)]; exact hδc.abs
    · refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_const.mul (hwc.mul ?_)
      have hq : Continuous fun σ => r0Scale N ^ 2 + ‖c.relPos t σ y₁ y₂‖ ^ 2 := by fun_prop
      exact continuous_const.div (hq.rpow_const fun _ => Or.inr (by norm_num))
        fun σ => by positivity
    · have hk := abs_kernD_le hr0 (c.relPos t σ y₁ y₂) ((fderiv ℝ (c.φ (t + σ) t) y₁ (0, d₁)).1 -
        (fderiv ℝ (c.φ (t + σ) t) y₂ (0, d₂)).1)
      have hk0 : 0 ≤ r0Scale N ^ 2 / (r0Scale N ^ 2 + ‖c.relPos t σ y₁ y₂‖ ^ 2) ^ (3 / 2 : ℝ) := by
        positivity
      have hw0 := (Real.exp_pos (-|σ| / tauScale N)).le
      rw [abs_mul, abs_of_nonneg hw0]
      have h3 : |kernD (r0Scale N) (c.relPos t σ y₁ y₂) ((fderiv ℝ (c.φ (t + σ) t) y₁ (0, d₁)).1 -
          (fderiv ℝ (c.φ (t + σ) t) y₂ (0, d₂)).1)| ≤ 3 / (2 * r0Scale N) * L *
          (r0Scale N ^ 2 / (r0Scale N ^ 2 + ‖c.relPos t σ y₁ y₂‖ ^ 2) ^ (3 / 2 : ℝ)) := by
        refine hk.trans ?_
        have := mul_le_mul_of_nonneg_left (hδ σ hσ)
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 3 / (2 * r0Scale N)) hk0)
        linarith
      have := mul_le_mul_of_nonneg_left h3 hw0
      linarith
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ σ in (-W)..W, Real.exp (-|σ| / tauScale N) *
      (r0Scale N ^ 2 / (r0Scale N ^ 2 + ‖c.relPos t σ y₁ y₂‖ ^ 2) ^ (3 / 2 : ℝ)) := ⟨_, rfl⟩
  rw [← hJ] at hIBP hvel ⊢
  refine (abs_add_le _ _).trans ?_
  have e : (r0Scale N)⁻¹ * Real.exp (-(Real.log N ^ 2)) + ((tauScale N)⁻¹ +
      3 / (2 * r0Scale N) * W * Real.exp ((1 + K) * W) * (‖d₁‖ + ‖d₂‖)) * J =
      (r0Scale N)⁻¹ * Real.exp (-(Real.log N ^ 2)) + (tauScale N)⁻¹ * J +
        3 / (2 * r0Scale N) * L * J := by rw [hL]; ring
  rw [e]
  linarith

/-- **Spatial part of `∂H`**: the derivative of `(1 + |d|²/m²)^{-2}` in direction `e` is at most
`4 |e|/m` times `(1 + |d|²/m²)^{-2}` (logarithmic gradient `≤ 4/m`, as `|d|/m ≤ 1 + |d|²/m²`). -/
theorem abs_spatial_deriv_le {m : ℝ} (hm : 0 < m) (d e : Pos) :
    |2 * inner ℝ d e / m ^ 2 * (-2) * (1 + ‖d‖ ^ 2 / m ^ 2) ^ ((-2 : ℝ) - 1)| ≤
      4 * ‖e‖ / m * (1 + ‖d‖ ^ 2 / m ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨x, hx⟩ : ∃ x, x = ‖d‖ / m := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hu : 1 + ‖d‖ ^ 2 / m ^ 2 = 1 + x ^ 2 := by rw [hx, div_pow]
  rw [hu]
  have hu0 : 0 < 1 + x ^ 2 := by positivity
  have hP0 : 0 ≤ (1 + x ^ 2) ^ (-2 : ℝ) := Real.rpow_nonneg hu0.le _
  rw [Real.rpow_sub hu0, Real.rpow_one]
  have hin : |inner ℝ d e| ≤ ‖d‖ * ‖e‖ := abs_real_inner_le_norm d e
  have hxu : x ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
  have e1 : 2 * inner ℝ d e / m ^ 2 * (-2) * ((1 + x ^ 2) ^ (-2 : ℝ) / (1 + x ^ 2)) =
      -(4 * (inner ℝ d e / (m ^ 2 * (1 + x ^ 2))) * (1 + x ^ 2) ^ (-2 : ℝ)) := by
    field_simp
    ring
  rw [e1, abs_neg, abs_mul, abs_mul, abs_of_nonneg hP0, abs_div,
    abs_of_pos (by positivity : 0 < m ^ 2 * (1 + x ^ 2))]
  have hdx : ‖d‖ = x * m := by rw [hx]; field_simp
  have key : |inner ℝ d e| / (m ^ 2 * (1 + x ^ 2)) ≤ ‖e‖ / m := by
    rw [div_le_div_iff₀ (by positivity) hm]
    calc |inner ℝ d e| * m ≤ ‖d‖ * ‖e‖ * m := mul_le_mul_of_nonneg_right hin hm.le
      _ = ‖e‖ * (m ^ 2 * x) := by rw [hdx]; ring
      _ ≤ ‖e‖ * (m ^ 2 * (1 + x ^ 2)) := by gcongr
  calc |(4 : ℝ)| * (|inner ℝ d e| / (m ^ 2 * (1 + x ^ 2))) * (1 + x ^ 2) ^ (-2 : ℝ)
      ≤ 4 * (‖e‖ / m) * (1 + x ^ 2) ^ (-2 : ℝ) := by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; gcongr
    _ = 4 * ‖e‖ / m * (1 + x ^ 2) ^ (-2 : ℝ) := by ring

/-- **Bound on `∂H`** (rev4 L636-645), under the hypotheses of `AvgCtx.abs_IintDeriv_le`:
`|∂H| ≤ r₀⁻¹ e^{-log²N} + (τ⁻¹ + (3/(2r₀)) W e^{(1+K)W} (|d₁| + |d₂|) + 4 |v₁' - v₂'|/m) H`,
with `v_j'` the position components of `y_j'`. -/
theorem AvgCtx.abs_HvisitDeriv_le {c : AvgCtx} (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) {N : ℕ} (hN : 1 ≤ N) {a b K t : ℝ}
    (hK : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (selfField c.ω c.f τ) x‖ ≤ K)
    (ha : a ≤ t - tauScale N * Real.log N ^ 2) (hb : t + tauScale N * Real.log N ^ 2 ≤ b)
    {y₁ y₂ y₁' y₂' : Phase} {d₁ d₂ : Pos}
    (hd₁ : y₁' - vlasovField (selfField c.ω c.f) t y₁ = (0, d₁))
    (hd₂ : y₂' - vlasovField (selfField c.ω c.f) t y₂ = (0, d₂)) :
    |c.HvisitDeriv N t y₁ y₂ y₁' y₂'| ≤ (r0Scale N)⁻¹ * Real.exp (-(Real.log N ^ 2)) +
      ((tauScale N)⁻¹ + 3 / (2 * r0Scale N) * (tauScale N * Real.log N ^ 2) *
        Real.exp ((1 + K) * (tauScale N * Real.log N ^ 2)) * (‖d₁‖ + ‖d₂‖) +
        4 * ‖y₁'.1 - y₂'.1‖ / mScale N) * c.Hvisit N t y₁ y₂ := by
  have hτ0 := tauScale_pos hN
  have hr0 := r0Scale_pos hN
  have hm0 := mScale_pos hN
  have hab : a ≤ b := by linarith [show 0 ≤ tauScale N * Real.log N ^ 2 by positivity]
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK a ⟨le_rfl, hab⟩ 0)
  have hX := c.abs_IintDeriv_le hf hφ hN hK ha hb hd₁ hd₂
  have hsp := abs_spatial_deriv_le hm0 (y₁.1 - y₂.1) (y₁'.1 - y₂'.1)
  obtain ⟨I, hI⟩ : ∃ I, I = c.Iint N t y₁ y₂ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = (r0Scale N)⁻¹ * Real.exp (-(Real.log N ^ 2)) := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (tauScale N)⁻¹ + 3 / (2 * r0Scale N) * (tauScale N * Real.log N ^ 2) *
      Real.exp ((1 + K) * (tauScale N * Real.log N ^ 2)) * (‖d₁‖ + ‖d₂‖) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (1 + ‖y₁.1 - y₂.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) := ⟨_, rfl⟩
  rw [← hI, ← hE, ← hΛ] at hX
  rw [← hP] at hsp
  have hI0 : 0 ≤ I := hI ▸ c.Iint_nonneg N t y₁ y₂
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hP0 : 0 ≤ P := by rw [hP]; exact Real.rpow_nonneg (by positivity) _
  have hH : c.Hvisit N t y₁ y₂ = I / (1 + I) + P := by rw [AvgCtx.Hvisit, hI, hP]
  unfold AvgCtx.HvisitDeriv
  rw [← hI, hH, ← hE, ← hΛ]
  refine (abs_add_le _ _).trans ?_
  have h1I : 0 < 1 + I := by linarith
  have hq0 : 0 ≤ I / (1 + I) := div_nonneg hI0 h1I.le
  have hfirst : |c.IintDeriv N t y₁ y₂ y₁' y₂' / (1 + I) ^ 2| ≤ E + Λ * (I / (1 + I)) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (1 + I) ^ 2), div_le_iff₀ (by positivity)]
    refine hX.trans ?_
    have hsq : 1 ≤ (1 + I) ^ 2 := by nlinarith
    have e2 : (E + Λ * (I / (1 + I))) * (1 + I) ^ 2 = E * (1 + I) ^ 2 + Λ * I * (1 + I) := by
      field_simp
    rw [e2]
    have h3 : E ≤ E * (1 + I) ^ 2 := le_mul_of_one_le_right hE0 hsq
    have h4 : Λ * I ≤ Λ * I * (1 + I) := le_mul_of_one_le_right (mul_nonneg hΛ0 hI0) (by linarith)
    linarith
  have hsecond : |2 * inner ℝ (y₁.1 - y₂.1) (y₁'.1 - y₂'.1) / mScale N ^ 2 * (-2) *
      (1 + ‖y₁.1 - y₂.1‖ ^ 2 / mScale N ^ 2) ^ ((-2 : ℝ) - 1)| ≤
      4 * ‖y₁'.1 - y₂'.1‖ / mScale N * P := hsp
  have hS0 : 0 ≤ 4 * ‖y₁'.1 - y₂'.1‖ / mScale N := by positivity
  have h5 : Λ * (I / (1 + I)) ≤ Λ * (I / (1 + I) + P) := mul_le_mul_of_nonneg_left (by linarith) hΛ0
  have h6 : 4 * ‖y₁'.1 - y₂'.1‖ / mScale N * P ≤
      4 * ‖y₁'.1 - y₂'.1‖ / mScale N * (I / (1 + I) + P) :=
    mul_le_mul_of_nonneg_left (by linarith) hS0
  have e3 : E + (Λ + 4 * ‖y₁'.1 - y₂'.1‖ / mScale N) * (I / (1 + I) + P) =
      E + Λ * (I / (1 + I) + P) + 4 * ‖y₁'.1 - y₂'.1‖ / mScale N * (I / (1 + I) + P) := by ring
  rw [e3]
  linarith

/-- The particle field minus the characteristic field is the force defect:
`(v_j, F_j) - (v_j, E_t(x_j)) = (0, ΔF_j)`. -/
theorem particleField_sub_vlasovField (c : AvgCtx) {N : ℕ} (t : ℝ) (Z : Config N) (j : Fin N) :
    particleField (maxCutoffKernel c.ω (shortCutoff N)) Z j -
      vlasovField (selfField c.ω c.f) t (Z j) = (0, forceDefect c.ω c.f t Z j) := by
  refine Prod.ext ?_ ?_
  · simp [particleField, vlasovField]
  · simp [particleField, vlasovField, forceDefect]

/-- **Row sum of `∂H`** (rev4 L636-645): if `|ΔF_k| ≤ F` and `|v_k| ≤ V` for every `k`, then
`|∑_{k≠i} ∂H_{ik}| ≤ N r₀⁻¹ e^{-log²N} + (τ⁻¹ + (3/r₀) W e^{(1+K)W} F + 8V/m) ∑_{k≠i} H_{ik}`
(`W = τ log²N`, window `[t - W, t + W] ⊆ [a, b]` with `‖∇E‖ ≤ K`). -/
theorem AvgCtx.abs_rowDeriv_le {c : AvgCtx} (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) {N : ℕ} (hN : 1 ≤ N) {a b K t : ℝ}
    (hK : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (selfField c.ω c.f τ) x‖ ≤ K)
    (ha : a ≤ t - tauScale N * Real.log N ^ 2) (hb : t + tauScale N * Real.log N ^ 2 ≤ b)
    (Z : Config N) (i : Fin N) {F V : ℝ}
    (hF : ∀ k, ‖forceDefect c.ω c.f t Z k‖ ≤ F) (hV : ∀ k, ‖(Z k).2‖ ≤ V) :
    |∑ k ∈ Finset.univ.erase i, c.HvisitDeriv N t (Z i) (Z k)
        (particleField (maxCutoffKernel c.ω (shortCutoff N)) Z i)
        (particleField (maxCutoffKernel c.ω (shortCutoff N)) Z k)| ≤
      N * ((r0Scale N)⁻¹ * Real.exp (-(Real.log N ^ 2))) +
      ((tauScale N)⁻¹ + 3 / r0Scale N * (tauScale N * Real.log N ^ 2) *
        Real.exp ((1 + K) * (tauScale N * Real.log N ^ 2)) * F + 8 * V / mScale N) *
        c.rowH N t Z i := by
  have hτ0 := tauScale_pos hN
  have hr0 := r0Scale_pos hN
  have hm0 := mScale_pos hN
  obtain ⟨E, hE⟩ : ∃ E, E = (r0Scale N)⁻¹ * Real.exp (-(Real.log N ^ 2)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 3 / (2 * r0Scale N) * (tauScale N * Real.log N ^ 2) *
      Real.exp ((1 + K) * (tauScale N * Real.log N ^ 2)) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have e1 : 3 / r0Scale N * (tauScale N * Real.log N ^ 2) *
      Real.exp ((1 + K) * (tauScale N * Real.log N ^ 2)) * F = G * (2 * F) := by
    rw [hG]; field_simp
  rw [← hE, e1]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (tauScale N)⁻¹ + G * (2 * F) + 8 * V / mScale N := ⟨_, rfl⟩
  rw [← hΛ]
  have hk : ∀ k ∈ Finset.univ.erase i, |c.HvisitDeriv N t (Z i) (Z k)
      (particleField (maxCutoffKernel c.ω (shortCutoff N)) Z i)
      (particleField (maxCutoffKernel c.ω (shortCutoff N)) Z k)| ≤
      E + Λ * c.Hvisit N t (Z i) (Z k) := by
    intro k _
    have h := c.abs_HvisitDeriv_le hf hφ hN hK ha hb (particleField_sub_vlasovField c t Z i)
      (particleField_sub_vlasovField c t Z k)
    rw [← hE, ← hG] at h
    refine h.trans ?_
    have hH0 := c.Hvisit_nonneg N t (Z i) (Z k)
    have hv : ‖((particleField (maxCutoffKernel c.ω (shortCutoff N)) Z i).1 -
        (particleField (maxCutoffKernel c.ω (shortCutoff N)) Z k).1)‖ ≤ 2 * V := by
      simp only [particleField]
      calc ‖(Z i).2 - (Z k).2‖ ≤ ‖(Z i).2‖ + ‖(Z k).2‖ := norm_sub_le _ _
        _ ≤ 2 * V := by linarith [hV i, hV k]
    have hd : G * (‖forceDefect c.ω c.f t Z i‖ + ‖forceDefect c.ω c.f t Z k‖) ≤ G * (2 * F) :=
      mul_le_mul_of_nonneg_left (by linarith [hF i, hF k]) hG0
    have hv' : 4 * ‖((particleField (maxCutoffKernel c.ω (shortCutoff N)) Z i).1 -
        (particleField (maxCutoffKernel c.ω (shortCutoff N)) Z k).1)‖ / mScale N ≤
        8 * V / mScale N := by
      rw [div_le_div_iff_of_pos_right hm0]; linarith
    have hcoef : (tauScale N)⁻¹ + G * (‖forceDefect c.ω c.f t Z i‖ + ‖forceDefect c.ω c.f t Z k‖) +
        4 * ‖((particleField (maxCutoffKernel c.ω (shortCutoff N)) Z i).1 -
          (particleField (maxCutoffKernel c.ω (shortCutoff N)) Z k).1)‖ / mScale N ≤ Λ := by
      rw [hΛ]; linarith
    have := mul_le_mul_of_nonneg_right hcoef hH0
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hk).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ N := by
    have := Finset.card_le_univ (Finset.univ.erase i)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have := mul_le_mul_of_nonneg_right hcard hE0
  have hrow : ∑ k ∈ Finset.univ.erase i, c.Hvisit N t (Z i) (Z k) = c.rowH N t Z i := rfl
  rw [hrow]
  linarith

/-- The derivative of the row sum along the particle flow, explicitly
(`AvgCtx.hasDerivAt_rowH_flow` with the local `C¹` data of `charC1Data_local`). -/
theorem AvgCtx.hasDerivAt_rowH_flow_of_char {c : AvgCtx} (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) {N : ℕ} (hN : 1 ≤ N)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow (maxCutoffKernel c.ω (shortCutoff N)) Φ)
    (t : ℝ) (Z : Config N) (i : Fin N) :
    HasDerivAt (fun s => c.rowH N (t + s) (Φ s Z) i)
      (∑ k ∈ Finset.univ.erase i, c.HvisitDeriv N t (Z i) (Z k)
        (particleField (maxCutoffKernel c.ω (shortCutoff N)) Z i)
        (particleField (maxCutoffKernel c.ω (shortCutoff N)) Z k)) 0 := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = tauScale N * Real.log N ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; have := tauScale_pos hN; positivity
  have hΦc : Continuous fun s => Φ s Z :=
    continuous_iff_continuousAt.2 fun s => (hΦ.deriv Z s).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hΦc.continuousOn
  have hρ : ∀ s : ℝ, |s| ≤ 1 → ∀ j, ‖(Φ s Z) j‖ < M + 1 := fun s hs j =>
    lt_of_le_of_lt ((norm_le_pi_norm (Φ s Z) j).trans (hM s (abs_le.1 hs))) (by linarith)
  obtain ⟨B, hC1⟩ := charC1Data_local hf hφ (a := t - 1 - W) (b := t + 1 + W) (by linarith)
    (M + 1)
  exact c.hasDerivAt_rowH_flow hf hφ hN hC1 one_pos (by rw [← hW]) (by rw [← hW]) hΦ Z i hρ

/-- `e^{-log²n} ≤ n⁻²` once `log n ≥ 2`. -/
theorem exp_neg_log_sq_le {n : ℝ} (hn : 0 < n) (hL : 2 ≤ Real.log n) :
    Real.exp (-(Real.log n ^ 2)) ≤ (n * n)⁻¹ := by
  have h1 : Real.exp (-(Real.log n ^ 2)) ≤ Real.exp (-(Real.log n + Real.log n)) :=
    Real.exp_le_exp.2 (by nlinarith)
  rwa [Real.exp_neg (Real.log n + Real.log n), Real.exp_add, Real.exp_log hn] at h1

/-- `r₀⁻¹ = N^{13/30} ≤ N`. -/
theorem inv_r0Scale_le {N : ℕ} (hN : 1 ≤ N) : (r0Scale N)⁻¹ ≤ N := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [r0Scale, ← Real.rpow_neg hN0, neg_neg]
  calc (N : ℝ) ^ (13 / 30 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = N := Real.rpow_one _

/-- The final comparison of `rowH_flow_deriv_bound`: the row bound of `AvgCtx.abs_rowDeriv_le`
is at most `C_A log²N D₀ (τ⁻¹ + τ p M/r₀ + p/m)` with
`C_A = 3 + 6 e^{1+|C|} |C_F| + 16 |C_v|`. -/
theorem rowDeriv_arith {n L τ r p Mm m D R C CF Cv F V : ℝ}
    (hn : 1 ≤ n) (hL : 2 ≤ L) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hr : 0 < r) (hrn : r⁻¹ ≤ n)
    (hp : 0 ≤ p) (hM : 0 ≤ Mm) (hm : 0 < m) (hD : 1 ≤ D) (hR0 : 0 ≤ R) (hR : R ≤ 2 * D)
    (hW : τ * L ^ 2 ≤ 1 / 2) (hF : F ≤ CF * p * Mm) (hV : V ≤ Cv * p)
    (hen : Real.exp (-(L ^ 2)) ≤ (n * n)⁻¹) :
    n * (r⁻¹ * Real.exp (-(L ^ 2))) + (τ⁻¹ + 3 / r * (τ * L ^ 2) *
        Real.exp ((1 + C) * (τ * L ^ 2)) * F + 8 * V / m) * R ≤
      (3 + 6 * Real.exp (1 + |C|) * |CF| + 16 * |Cv|) * L ^ 2 * D *
        (τ⁻¹ + τ * p * Mm / r + p / m) := by
  have hn0 : 0 < n := by linarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hW0 : 0 ≤ τ * L ^ 2 := by positivity
  have hP1 : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).2 hτ1
  have hP2 : 0 ≤ τ * p * Mm / r := by positivity
  have hP3 : 0 ≤ p / m := by positivity
  have hE : n * (r⁻¹ * Real.exp (-(L ^ 2))) ≤ 1 := by
    calc n * (r⁻¹ * Real.exp (-(L ^ 2))) ≤ n * (n * (n * n)⁻¹) := by
          gcongr
      _ = 1 := by field_simp
  have he : Real.exp ((1 + C) * (τ * L ^ 2)) ≤ Real.exp (1 + |C|) := by
    apply Real.exp_le_exp.2
    have h1 : (1 + C) * (τ * L ^ 2) ≤ (1 + |C|) * (τ * L ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hW0
    have h2 : (1 + |C|) * (τ * L ^ 2) ≤ (1 + |C|) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = Real.exp (1 + |C|) := ⟨_, rfl⟩
  rw [← hE1] at he ⊢
  have hE10 : 0 ≤ E1 := hE1 ▸ (Real.exp_pos _).le
  have hFt : 3 / r * (τ * L ^ 2) * Real.exp ((1 + C) * (τ * L ^ 2)) * F ≤
      L ^ 2 * (3 * E1 * |CF| * (τ * p * Mm / r)) := by
    have hF' : F ≤ |CF| * p * Mm :=
      hF.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self CF) hp) hM)
    have h1 : Real.exp ((1 + C) * (τ * L ^ 2)) * F ≤ E1 * (|CF| * p * Mm) :=
      (mul_le_mul_of_nonneg_left hF' (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right he (by positivity))
    have h2 : 3 / r * (τ * L ^ 2) * Real.exp ((1 + C) * (τ * L ^ 2)) * F =
        3 * (τ * L ^ 2) / r * (Real.exp ((1 + C) * (τ * L ^ 2)) * F) := by ring
    have h3 : L ^ 2 * (3 * E1 * |CF| * (τ * p * Mm / r)) =
        3 * (τ * L ^ 2) / r * (E1 * (|CF| * p * Mm)) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hVt : 8 * V / m ≤ L ^ 2 * (8 * |Cv| * (p / m)) := by
    have h0 : V ≤ |Cv| * p := hV.trans (mul_le_mul_of_nonneg_right (le_abs_self Cv) hp)
    have h1 : 8 * V / m ≤ 8 * |Cv| * (p / m) := by
      rw [div_le_iff₀ hm]
      have : 8 * |Cv| * (p / m) * m = 8 * (|Cv| * p) := by field_simp
      rw [this]; linarith
    exact h1.trans (le_mul_of_one_le_left (by positivity) hL2)
  obtain ⟨Λ', hΛ'⟩ : ∃ Λ', Λ' = L ^ 2 * (τ⁻¹ + 3 * E1 * |CF| * (τ * p * Mm / r) +
      8 * |Cv| * (p / m)) := ⟨_, rfl⟩
  have hΛ'0 : 0 ≤ Λ' := by rw [hΛ']; positivity
  have hΛ : τ⁻¹ + 3 / r * (τ * L ^ 2) * Real.exp ((1 + C) * (τ * L ^ 2)) * F + 8 * V / m ≤ Λ' := by
    have h1 : τ⁻¹ ≤ L ^ 2 * τ⁻¹ := le_mul_of_one_le_left (by positivity) hL2
    have e : Λ' = L ^ 2 * τ⁻¹ + L ^ 2 * (3 * E1 * |CF| * (τ * p * Mm / r)) +
        L ^ 2 * (8 * |Cv| * (p / m)) := by rw [hΛ']; ring
    rw [e]; linarith
  have h1 : (τ⁻¹ + 3 / r * (τ * L ^ 2) * Real.exp ((1 + C) * (τ * L ^ 2)) * F + 8 * V / m) * R ≤
      Λ' * (2 * D) :=
    (mul_le_mul_of_nonneg_right hΛ hR0).trans (mul_le_mul_of_nonneg_left hR hΛ'0)
  have h2 : 1 ≤ L ^ 2 * D * τ⁻¹ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL2 hD) hP1
  have key : (3 + 6 * E1 * |CF| + 16 * |Cv|) * L ^ 2 * D * (τ⁻¹ + τ * p * Mm / r + p / m) -
      (L ^ 2 * D * τ⁻¹ + Λ' * (2 * D)) = L ^ 2 * D * (3 * (τ * p * Mm / r) + 3 * (p / m) +
        6 * (E1 * |CF|) * (τ⁻¹ + p / m) + 16 * |Cv| * (τ⁻¹ + τ * p * Mm / r)) := by
    rw [hΛ']; ring
  have hkey0 : 0 ≤ L ^ 2 * D * (3 * (τ * p * Mm / r) + 3 * (p / m) +
      6 * (E1 * |CF|) * (τ⁻¹ + p / m) + 16 * |Cv| * (τ⁻¹ + τ * p * Mm / r)) := by positivity
  linarith

end CoulombCutoff
