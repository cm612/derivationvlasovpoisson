module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S4Average.Caps
public import CoulombCutoff.Short.S4Average.Exponents
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The visit counters `I` and `H`

Realises the definitions at rev4 L576-582 (node A.S4.7; R4.4.7): with `r₀ = (Nτ)^{-1/2}`,
`I := ∫_{-τ log²N}^{τ log²N} e^{-|s|/τ} r₀² (r₀² + |R_s|²)^{-3/2} ds` and
`H := I/(1+I) + (1 + |R_0|²/m²)^{-2}`, and the claim `N ‖H‖_{row,1} ≲ 1` "since
`N τ r₀² = N m³ = 1`".
Lean form: `AvgCtx.Iint`, `AvgCtx.Hvisit`; `Hvisit_row_le` states `0 ≤ H ≤ 2`, the symmetry
`H(z,z') = H(z',z)` (both are hypotheses of Lemma 4, A.S3.8, see Q8) and the row bound
`N ∫ H(z,·) dμ_t ≤ C (log N)^κ` (the `≲` of §3, which allows a power of `log N`).
Differs from the paper: the symmetry and `H ≤ 2` are stated (needed by `OmitStatement`).

Main declarations: `AvgCtx.Iint`, `AvgCtx.Hvisit`, `Hvisit_row_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `I(z, z') = ∫_{-τ log²N}^{τ log²N} e^{-|s|/τ} r₀² (r₀² + |R_s|²)^{-3/2} ds`
(rev4 L577; A.S4.7). -/
noncomputable def AvgCtx.Iint (c : AvgCtx) (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  ∫ s in (-(tauScale N * Real.log N ^ 2))..(tauScale N * Real.log N ^ 2),
    Real.exp (-|s| / tauScale N) * r0Scale N ^ 2 /
      (r0Scale N ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ)

/-- `H := I/(1+I) + (1 + |R_0|²/m²)^{-2}` (rev4 L578; A.S4.7). -/
noncomputable def AvgCtx.Hvisit (c : AvgCtx) (N : ℕ) (t : ℝ) (z z' : Phase) : ℝ :=
  c.Iint N t z z' / (1 + c.Iint N t z z') + (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ)

/-- `I ≥ 0` (the integrand is nonnegative and the interval is oriented). -/
theorem AvgCtx.Iint_nonneg (c : AvgCtx) (N : ℕ) (t : ℝ) (z z' : Phase) : 0 ≤ c.Iint N t z z' := by
  unfold AvgCtx.Iint
  have hτ : 0 ≤ tauScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply intervalIntegral.integral_nonneg
  · have : 0 ≤ tauScale N * Real.log N ^ 2 := by positivity
    linarith
  · intro s _
    positivity

/-- `I(z', z) = I(z, z')` (`R_s` changes sign). -/
theorem AvgCtx.Iint_comm (c : AvgCtx) (N : ℕ) (t : ℝ) (z z' : Phase) :
    c.Iint N t z z' = c.Iint N t z' z := by
  unfold AvgCtx.Iint
  congr 1
  ext s
  simp only [AvgCtx.relPos]
  rw [← norm_neg, neg_sub]

/-- The second term of `H`: `(1 + |R_0|²/m²)^{-2}`, in `[0,1]` and symmetric. -/
theorem Hvisit_second_mem (N : ℕ) (z z' : Phase) :
    0 ≤ (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) ∧
      (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) ≤ 1 := by
  have h0 : 0 ≤ ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ⟨Real.rpow_nonneg (by linarith) _,
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)⟩

/-- `I/(1+I) ∈ [0,1)` for `I ≥ 0`. -/
theorem frac_mem {I : ℝ} (hI : 0 ≤ I) : 0 ≤ I / (1 + I) ∧ I / (1 + I) ≤ 1 := by
  refine ⟨div_nonneg hI (by linarith), ?_⟩
  rw [div_le_one (by linarith)]; linarith

/-- Spatial-density comparison: for a nonnegative integrable `g` on `Pos`,
`∫ g(x) dμ_σ(x,v) ≤ |C| (∫ e^{-c'|v|} dv) ∫ g` (from `f_σ ≤ |C| e^{-c'|v|}`, Tonelli). -/
theorem integral_fst_le_of_vpBounds {ω : ℝ} {f : ℝ → Phase → ℝ} {σ c' C : ℝ} (hc' : 0 < c')
    (h : VPBounds ω f σ c' C) {g : Pos → ℝ} (hg0 : ∀ y, 0 ≤ g y) (hg : Integrable g volume) :
    ∫ w, g w.1 ∂(vlasovMeasure f σ) ≤
      |C| * (∫ v : Pos, Real.exp (-(c' * ‖v‖))) * ∫ y, g y := by
  have hfc : Continuous (f σ) := by
    have : f σ = fun z => Real.exp (Real.log (f σ z)) := by
      funext z; rw [Real.exp_log (h.pos z)]
    rw [this]
    exact Real.continuous_exp.comp h.logContDiff.continuous
  have hE : Integrable (fun v : Pos => |C| * Real.exp (-(c' * ‖v‖))) volume :=
    (integrable_exp_neg_norm_pos hc').const_mul _
  have hG : Integrable (fun w : Phase => g w.1 * (|C| * Real.exp (-(c' * ‖w.2‖)))) volume := by
    have := Integrable.mul_prod (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos)) hg hE
    exact this
  rw [integral_vlasovMeasure hfc (fun z => (h.pos z).le)]
  have hle : ∫ w : Phase, f σ w * g w.1 ≤ ∫ w : Phase, g w.1 * (|C| * Real.exp (-(c' * ‖w.2‖))) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w =>
      mul_nonneg (h.pos w).le (hg0 _)) hG (Filter.Eventually.of_forall fun w => ?_)
    beta_reduce
    rw [mul_comm (f σ w)]
    exact mul_le_mul_of_nonneg_left ((h.decay w).trans (by
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)) (hg0 _)
  refine hle.trans (le_of_eq ?_)
  rw [show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    integral_prod_mul (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos)) g
      (fun v : Pos => |C| * Real.exp (-(c' * ‖v‖))), integral_const_mul]
  ring

/-- `(1 + |w|²)^{-2}` is integrable on `ℝ³`. -/
theorem integrable_one_add_sq_rpow : Integrable (fun w : Pos => (1 + ‖w‖ ^ 2) ^ (-2 : ℝ)) volume := by
  have h4 : Integrable (fun w : Pos => (1 + ‖w‖) ^ (-(4 : ℝ))) volume := by
    apply integrable_one_add_norm
    simp only [finrank_euclideanSpace_fin]; norm_num
  refine Integrable.mono' (h4.const_mul 4) ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact (Continuous.rpow_const (by fun_prop) (fun w => Or.inl (by positivity))).aestronglyMeasurable
  · have ha := norm_nonneg w
    set a := ‖w‖ with ha'
    have e1 : (1 + a ^ 2) ^ (-2 : ℝ) = ((1 + a ^ 2) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]; norm_cast
    have e2 : (1 + a) ^ (-(4 : ℝ)) = ((1 + a) ^ 4)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]; norm_cast
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), e1, e2]
    have h1 : (1 + a) ^ 4 ≤ 4 * (1 + a ^ 2) ^ 2 := by
      have : (1 + a) ^ 2 ≤ 2 * (1 + a ^ 2) := by nlinarith [sq_nonneg (1 - a)]
      calc (1 + a) ^ 4 = ((1 + a) ^ 2) ^ 2 := by ring
        _ ≤ (2 * (1 + a ^ 2)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
        _ = 4 * (1 + a ^ 2) ^ 2 := by ring
    have h2 := inv_anti₀ (by positivity) h1
    calc ((1 + a ^ 2) ^ 2)⁻¹ = 4 * (4 * (1 + a ^ 2) ^ 2)⁻¹ := by field_simp
      _ ≤ 4 * ((1 + a) ^ 4)⁻¹ := by gcongr

/-- Row bound of the second term of `H` (`N m³ = 1`; `f_t ≤ C e^{-c'|v|}`, Tonelli, scaling of
`∫ (1+|w|²)^{-2} dw`). -/
theorem Hvisit_second_row :
    ∀ c' > 0, ∀ C : ℝ, ∃ C₀ : ℝ, ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ), VPBounds ω f t c' C →
    ∀ N : ℕ, 1 ≤ N → ∀ z : Phase,
      (N : ℝ) * ∫ z', (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) ∂(vlasovMeasure f t) ≤ C₀ := by
  intro c' hc' C
  set J : ℝ := ∫ w : Pos, (1 + ‖w‖ ^ 2) ^ (-2 : ℝ) with hJ
  set Ev : ℝ := ∫ v : Pos, Real.exp (-(c' * ‖v‖)) with hEv
  have hJ0 : 0 ≤ J := integral_nonneg fun w => Real.rpow_nonneg (by positivity) _
  have hEv0 : 0 ≤ Ev := integral_nonneg fun v => (Real.exp_pos _).le
  refine ⟨|C| * Ev * J, ?_⟩
  intro ω f t h N hN z
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : 0 < mScale N := mScale_pos hN
  set hfun : Pos → ℝ := fun w => (1 + ‖w‖ ^ 2) ^ (-2 : ℝ) with hhf
  set g : Pos → ℝ := fun y => (1 + ‖z.1 - y‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) with hg
  have hgeq : g = fun y => (fun w => hfun ((mScale N)⁻¹ • w)) (z.1 - y) := by
    funext y
    simp only [hg, hhf, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm)]
    congr 2
    field_simp
  have hgi : Integrable g volume := by
    rw [hgeq]
    exact (integrable_one_add_sq_rpow.comp_smul (inv_pos.2 hm).ne').comp_sub_left z.1
  have hg0 : ∀ y, 0 ≤ g y := fun y => Real.rpow_nonneg
    (add_nonneg zero_le_one (div_nonneg (sq_nonneg _) (sq_nonneg _))) _
  have hgint : ∫ y, g y = mScale N ^ 3 * J := by
    rw [hgeq, integral_sub_left_eq_self (fun w => hfun ((mScale N)⁻¹ • w)) volume z.1,
      Measure.integral_comp_smul]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul]
    rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
  have key := integral_fst_le_of_vpBounds hc' h hg0 hgi
  have hN3 : (N : ℝ) * mScale N ^ 3 = 1 := (averaging_exponent_inequalities.2.2.2.1 N hN).2
  calc (N : ℝ) * ∫ z', g z'.1 ∂(vlasovMeasure f t) ≤ N * (|C| * Ev * ∫ y, g y) :=
        mul_le_mul_of_nonneg_left key hNpos.le
    _ = |C| * Ev * J * ((N : ℝ) * mScale N ^ 3) := by rw [hgint]; ring
    _ = |C| * Ev * J := by rw [hN3, mul_one]

/-- Spatial kernel bound: `sup_x ∫ (r₀² + |x - y|²)^{-3/2} dμ_σ(y, w) ≲ (log N)^κ`, uniformly in
`σ` with `VPBounds`.  Hint: split `1 = 1_{|x-y| ≤ 1} + 1_{|x-y| > 1}`; on `|x-y| > 1` the integrand is
`≤ 1` and `μ_σ` is a probability measure; on the ball use `integral_fst_le_of_vpBounds` with
`g = 1_{B(x,1)} (r₀²+|x-·|²)^{-3/2}` and polar coordinates (`integral_fun_norm_addHaar`):
`∫_{B(0,1)} (r₀²+|y|²)^{-3/2} dy = 3 |B₁| ∫₀¹ y² (r₀²+y²)^{-3/2} dy ≤ 3 |B₁| (1/3 + log(1/r₀))`
(use `y²(r₀²+y²)^{-3/2} ≤ min(y²/r₀³, 1/y)`), and `log(1/r₀) = (13/30) log N`. -/
theorem spatial_kernel_bound :
    ∀ c' > 0, ∀ C : ℝ, ∃ Cb κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (σ : ℝ), VPBounds ω f σ c' C → ∀ x : Pos,
      ∫ w, 1 / (r0Scale N ^ 2 + ‖x - w.1‖ ^ 2) ^ (3 / 2 : ℝ) ∂(vlasovMeasure f σ) ≤
        Cb * Real.log N ^ κ := by
  sorry

/-- Tonelli + transport step for `I`: if the spatial kernel integrals are `≤ Bd` at all times
`σ ∈ [-1, T+1]`, then `I(z, ·)` is `μ_t`-integrable with `∫ I dμ_t ≤ 2 τ r₀² Bd`
(`τ log²N ≤ 1`).  Hint: `Iint` is the integral over `s ∈ [-X, X]` of a nonnegative function
continuous in `s`, measurable in `z'` (`φ_{t+s,t}` is measurable by
`measurePreserving_characteristic`; `measurable_uncurry_of_continuous_of_measurable`); Tonelli
(`lintegral_lintegral_swap`/`integral_integral_swap`) puts `∫ dμ_t(z')` inside; for fixed `s` the
characteristic `φ_{t+s,t}` pushes `μ_t` to `μ_{t+s}` (`map_characteristic_eq`, `t + s ∈ [-1, T+1]`
as `|s| ≤ X ≤ 1`), so `∫ (r₀²+|x_s - x'_s|²)^{-3/2} dμ_t(z') = ∫ (r₀²+|x_s - y|²)^{-3/2}
dμ_{t+s}(y,w) ≤ Bd`; finally `∫_{-X}^{X} e^{-|s|/τ} ds ≤ 2τ` (`integral_exp_neg_mul`-type). -/
theorem Iint_row_of_spatial :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 1 ≤ N → tauScale N * Real.log N ^ 2 ≤ 1 → ∀ Bd : ℝ,
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    (∀ σ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x : Pos,
      ∫ w, 1 / (r0Scale N ^ 2 + ‖x - w.1‖ ^ 2) ^ (3 / 2 : ℝ) ∂(vlasovMeasure c.f σ) ≤ Bd) →
    ∀ z : Phase, Integrable (fun z' => c.Iint N t z z') (vlasovMeasure c.f t) ∧
      ∫ z', c.Iint N t z z' ∂(vlasovMeasure c.f t) ≤ 2 * tauScale N * r0Scale N ^ 2 * Bd := by
  sorry

/-- Row bound of `I`, `N ∫ I(z, z') dμ_t(z') ≲ (log N)^κ`, together with integrability
(from `spatial_kernel_bound`, `Iint_row_of_spatial` and `N τ r₀² = 1`). -/
theorem Iint_row_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₇ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      Integrable (fun z' => c.Iint N t z z') (vlasovMeasure c.f t) ∧
      (N : ℝ) * ∫ z', c.Iint N t z z' ∂(vlasovMeasure c.f t) ≤ C₇ * Real.log N ^ κ := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cb, κ, Nb, hb⟩ := spatial_kernel_bound c' hc' C
  have hX : Filter.Tendsto (fun N : ℕ => Real.log N ^ (2 : ℝ) * tauScale N) Filter.atTop
      (nhds 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 2 / 15)
      (by norm_num)).tendsto_div_nhds_zero
    refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have h0 : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp, tauScale, div_eq_mul_inv]
    rw [← Real.rpow_neg h0.le]
  obtain ⟨NX, hNX⟩ := Filter.eventually_atTop.1 (hX.eventually (Iic_mem_nhds (zero_lt_one : (0:ℝ) < 1)))
  refine ⟨2 * Cb, κ, max (max Nb NX) 1, ?_⟩
  intro N hN c hc t ht z
  have hNb : Nb ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNX' : NX ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hXN : tauScale N * Real.log N ^ 2 ≤ 1 := by
    have := hNX N hNX'
    rw [Real.rpow_two] at this
    linarith [mul_comm (tauScale N) (Real.log N ^ 2)]
  obtain ⟨hi, hle⟩ := Iint_row_of_spatial χ hχ ω hω T hT c' hc' C Ψ N hN1 hXN
    (Cb * Real.log N ^ κ) c hc t ht (fun σ hσ x => hb N hNb c.ω c.f σ (hc.2.2.bounds σ hσ) x) z
  refine ⟨hi, ?_⟩
  have h1 : (N : ℝ) * (tauScale N * r0Scale N ^ 2) = 1 := by
    have := (averaging_exponent_inequalities.2.2.2.1 N hN1).1
    linarith [mul_assoc (N : ℝ) (tauScale N) (r0Scale N ^ 2)]
  calc (N : ℝ) * ∫ z', c.Iint N t z z' ∂(vlasovMeasure c.f t)
      ≤ N * (2 * tauScale N * r0Scale N ^ 2 * (Cb * Real.log N ^ κ)) :=
        mul_le_mul_of_nonneg_left hle hNpos.le
    _ = 2 * (N * (tauScale N * r0Scale N ^ 2)) * (Cb * Real.log N ^ κ) := by ring
    _ = 2 * Cb * Real.log N ^ κ := by rw [h1]; ring

/-- **`H` is admissible for Lemma 4 and `N ‖H‖_{row,1} ≲ 1`** (A.S4.7; R4.4.7). -/
theorem Hvisit_row_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₇ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ z z', 0 ≤ c.Hvisit N t z z' ∧ c.Hvisit N t z z' ≤ 2) ∧
      (∀ z z', c.Hvisit N t z z' = c.Hvisit N t z' z) ∧
      (∀ z, (N : ℝ) * ∫ z', c.Hvisit N t z z' ∂(vlasovMeasure c.f t) ≤
        C₇ * Real.log N ^ κ) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₇, κ, N₀, hI⟩ := Iint_row_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₀, hC₀⟩ := Hvisit_second_row c' hc' C
  refine ⟨|C₇| + |C₀|, max κ 0, max N₀ 3, ?_⟩
  intro N hN c hc t ht
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb := hc.2.2.bounds t hmem
  have := vlasovMeasure_isProbability hb
  refine ⟨fun z z' => ?_, fun z z' => ?_, fun z => ?_⟩
  · have h1 := frac_mem (c.Iint_nonneg N t z z')
    have h2 := Hvisit_second_mem N z z'
    unfold AvgCtx.Hvisit
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · unfold AvgCtx.Hvisit
    rw [c.Iint_comm N t z z', norm_sub_rev]
  · obtain ⟨hIi, hIb⟩ := hI N hN0 c hc t ht z
    set μ := vlasovMeasure c.f t with hμ
    have hlog : 1 ≤ Real.log N := by
      have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    have hBc : Continuous fun z' : Phase => (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) := by
      refine Continuous.rpow_const (by fun_prop) (fun z' => Or.inl ?_)
      have : 0 ≤ ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hBi : Integrable (fun z' : Phase => (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ)) μ :=
      Integrable.of_bound hBc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z' => by
        have := Hvisit_second_mem N z z'
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact this.2)
    have hAm : AEStronglyMeasurable (fun z' => c.Iint N t z z' / (1 + c.Iint N t z z')) μ := by
      have hg : Measurable fun x : ℝ => x / (1 + x) :=
        measurable_id.div (measurable_const.add measurable_id)
      exact (hg.comp_aemeasurable hIi.aemeasurable).aestronglyMeasurable
    have hAle : ∀ z', c.Iint N t z z' / (1 + c.Iint N t z z') ≤ c.Iint N t z z' := by
      intro z'
      have h0 := c.Iint_nonneg N t z z'
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hAi : Integrable (fun z' => c.Iint N t z z' / (1 + c.Iint N t z z')) μ :=
      Integrable.mono' hIi hAm (Filter.Eventually.of_forall fun z' => by
        have := frac_mem (c.Iint_nonneg N t z z')
        rw [Real.norm_eq_abs, abs_of_nonneg this.1]; exact hAle z')
    have hsplit : ∫ z', c.Hvisit N t z z' ∂μ = (∫ z', c.Iint N t z z' / (1 + c.Iint N t z z') ∂μ) +
        ∫ z', (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) ∂μ := by
      unfold AvgCtx.Hvisit
      exact integral_add hAi hBi
    have hAI : ∫ z', c.Iint N t z z' / (1 + c.Iint N t z z') ∂μ ≤ ∫ z', c.Iint N t z z' ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun z' =>
        (frac_mem (c.Iint_nonneg N t z z')).1) hIi (Filter.Eventually.of_forall hAle)
    have hB := hC₀ c.ω c.f t hb N hN1 z
    have hlogκ : Real.log N ^ κ ≤ Real.log N ^ (max κ 0) :=
      Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
    have hlog0 : 1 ≤ Real.log N ^ (max κ 0) := Real.one_le_rpow hlog (le_max_right _ _)
    have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have e1 : C₇ * Real.log N ^ κ ≤ |C₇| * Real.log N ^ (max κ 0) :=
      mul_le_mul (le_abs_self _) hlogκ (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
    have e2 : C₀ ≤ |C₀| * Real.log N ^ (max κ 0) := by
      calc C₀ ≤ |C₀| := le_abs_self _
        _ = |C₀| * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog0 (abs_nonneg _)
    rw [hsplit, mul_add]
    have := mul_le_mul_of_nonneg_left hAI hNpos
    nlinarith

end CoulombCutoff
