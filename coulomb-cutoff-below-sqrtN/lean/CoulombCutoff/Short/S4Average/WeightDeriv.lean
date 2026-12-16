module

public import CoulombCutoff.Short.S4Average.Weights
public import CoulombCutoff.Short.S3Product.Parameter
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.MeanValue
public import CoulombCutoff.Short.S4Average.VisitH
public import CoulombCutoff.Short.S3Product.ForceRows

/-!
# Derivative of the weights

Realises rev4 L636-645 (node A.S4.14; R4.4.14): with parameter `A`, `max_i |v_i| ≲_A p` (exponential
moment), and
`|𝔇_N w_i| ≲ τ⁻¹ + τ p M/r₀ + p/m ≲ N^{0.474}` ("translation and integration by parts in `I` cost
`O(I/τ)`, differentiating in velocity costs `C τ log²N/r₀` times `I`, the spatial term in `H` has
logarithmic gradient `≤ C/m`; by `eq:force`").
Lean form: along any particle flow `Φ` of `K_ε`, outside a set of parameter `A`, every `w_i` has a
derivative along the flow (`HasDNDerivAt`) bounded by `C_A (log N)^κ (τ⁻¹ + τ p M/r₀ + p/m)`;
the comparison `τ⁻¹ + τ p M/r₀ + p/m ≲ N^{0.474}` is `averaging_exponent_inequalities`
(A.S4.24).  `𝔇_N w_i = 0` where `w_i ∈ {0,1}` is a separate deterministic statement
(`DN_weight_eq_zero`), used in A.S4.23.
Differs from the paper: existence of the derivative is asserted (the paper's "understood almost
everywhere" is not needed for `w_i`, which is `C¹` in `Z` since `E ∈ C²_b`).

Main declarations: `DN_weight_le`, `DN_weight_eq_zero`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `χ` is quadratically flat at its extremal values: there is `K` with
`|χ x - χ x₀| ≤ K (x - x₀)²` whenever `χ x₀ ∈ {0, 1}` (such `x₀` is a global extremum of the
non-increasing profile with values in `[0,1]`, so `χ'(x₀) = 0`; `χ'` is `C¹` with compact support,
hence Lipschitz; mean value theorem). -/
theorem profile_quadratic_at {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x₀ : ℝ, (χ x₀ = 0 ∨ χ x₀ = 1) → ∀ x : ℝ, |χ x - χ x₀| ≤ K * (x - x₀) ^ 2 := by
  have hd : Differentiable ℝ χ := hχ.contDiff.differentiable (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv χ) := by
    have := (contDiff_succ_iff_deriv (n := 1) (𝕜 := ℝ) (f := χ)).1 (by norm_num; exact hχ.contDiff)
    exact this.2.2
  have hsupp : HasCompactSupport (deriv χ) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 2)) fun x hx => ?_
    rcases not_and_or.1 (show ¬ (1 ≤ x ∧ x ≤ 2) from hx) with h | h
    · have hx1 : x < 1 := not_le.1 h
      have : χ =ᶠ[nhds x] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hx1) fun y hy => hχ.eq_one y (le_of_lt hy)
      rw [this.deriv_eq]; simp
    · have hx2 : 2 < x := not_le.1 h
      have : χ =ᶠ[nhds x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx2) fun y hy => hχ.eq_zero y (le_of_lt hy)
      rw [this.deriv_eq]; simp
  obtain ⟨L, hL⟩ := hd1.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  have h0 : ∀ y, 0 ≤ χ y := fun y => by
    by_cases h : y ≤ 2
    · have := hχ.antitone h
      rwa [hχ.eq_zero 2 le_rfl] at this
    · exact (hχ.eq_zero y (by linarith)).symm ▸ le_rfl
  have h1 : ∀ y, χ y ≤ 1 := fun y => by
    by_cases h : y ≤ 1
    · rw [hχ.eq_one y h]
    · have := hχ.antitone (not_le.mp h).le
      rwa [hχ.eq_one 1 le_rfl] at this
  refine ⟨L, L.coe_nonneg, fun x₀ hx₀ x => ?_⟩
  have hder0 : deriv χ x₀ = 0 := by
    rcases hx₀ with h | h
    · have hmin : IsLocalMin χ x₀ :=
        Filter.Eventually.of_forall fun y => by simp only [h]; exact h0 y
      exact hmin.deriv_eq_zero
    · have hmax : IsLocalMax χ x₀ :=
        Filter.Eventually.of_forall fun y => by simp only [h]; exact h1 y
      exact hmax.deriv_eq_zero
  have hbound : ∀ ξ ∈ Set.uIcc x₀ x, ‖deriv χ ξ‖ ≤ L * |x - x₀| := by
    intro ξ hξ
    have h1 : ‖deriv χ ξ - deriv χ x₀‖ ≤ L * ‖ξ - x₀‖ := by
      have := hL.dist_le_mul ξ x₀
      simpa [dist_eq_norm] using this
    rw [hder0, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rw [Real.norm_eq_abs]
    rcases le_total x₀ x with hle | hle
    · rw [Set.uIcc_of_le hle] at hξ
      rw [abs_of_nonneg (by linarith [hξ.1]), abs_of_nonneg (by linarith [hξ.1, hξ.2])]
      linarith [hξ.2]
    · rw [Set.uIcc_of_ge hle] at hξ
      rw [abs_of_nonpos (by linarith [hξ.2]), abs_of_nonpos (by linarith [hξ.1, hξ.2])]
      linarith [hξ.1]
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := χ) (f' := deriv χ)
    (s := Set.uIcc x₀ x) (C := L * |x - x₀|) (fun ξ _ => (hd ξ).hasDerivAt.hasDerivWithinAt)
    hbound (convex_uIcc _ _) Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  calc |χ x - χ x₀| ≤ L * |x - x₀| * |x - x₀| := this
    _ = L * (x - x₀) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- A function that is Lipschitz at `0` composed with `χ (D⁻¹ ·)` has derivative `0` at `0` when
`χ (D⁻¹ g 0) ∈ {0, 1}` (`profile_quadratic_at`: the increment is `O(s²) = o(s)`). -/
theorem hasDerivAt_profile_comp_flat {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) (g : ℝ → ℝ) (D L δ : ℝ)
    (hδ : 0 < δ) (hg : ∀ s : ℝ, |s| < δ → |g s - g 0| ≤ L * |s|)
    (h0 : χ (D⁻¹ * g 0) = 0 ∨ χ (D⁻¹ * g 0) = 1) :
    HasDerivAt (fun s => χ (D⁻¹ * g s)) 0 0 := by
  obtain ⟨K, hK0, hK⟩ := profile_quadratic_at hχ
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : ℝ => χ (D⁻¹ * g (0 + h)) - χ (D⁻¹ * g 0) - h • (0 : ℝ)) =O[nhds 0]
      fun h : ℝ => h ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (K * (D⁻¹ * L) ^ 2) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    simp only [zero_add, smul_zero, sub_zero, Real.norm_eq_abs]
    have h1 := hK _ h0 (D⁻¹ * g s)
    have h2 : |D⁻¹ * g s - D⁻¹ * g 0| ≤ |D⁻¹ * L| * |s| := by
      calc |D⁻¹ * g s - D⁻¹ * g 0| = |D⁻¹| * |g s - g 0| := by rw [← mul_sub, abs_mul]
        _ ≤ |D⁻¹| * (|L| * |s|) := mul_le_mul_of_nonneg_left
            ((hg s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _)))
            (abs_nonneg _)
        _ = |D⁻¹ * L| * |s| := by rw [abs_mul]; ring
    refine h1.trans ?_
    have h3 : (D⁻¹ * g s - D⁻¹ * g 0) ^ 2 ≤ (|D⁻¹ * L| * |s|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    calc K * (D⁻¹ * g s - D⁻¹ * g 0) ^ 2 ≤ K * (|D⁻¹ * L| * |s|) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 hK0
      _ = K * (D⁻¹ * L) ^ 2 * |s ^ 2| := by
          have : |s ^ 2| = s ^ 2 := abs_of_nonneg (sq_nonneg s)
          rw [this, mul_pow, sq_abs, sq_abs]; ring
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))

/-- **Row sum along the flow is Lipschitz at `0`** (`C¹`-regularity in `s` of
`s ↦ ∑_{k≠i} H_{ik}(t+s, Φ_s Z)`; used only qualitatively in `DN_weight_eq_zero`).
Hint: for `|s| < 1`, `t + s ∈ [-1, T+1]` so `VPBounds` hold; (i) `s ↦ Φ_s Z` is Lipschitz near
`0` (`IsParticleFlow.deriv`, `particleField` continuous hence locally bounded; mean value
inequality); (ii) `(s, σ, z) ↦ φ(t+s+σ, t+s, z)` is locally Lipschitz with constant uniform in
`σ ∈ [-τ log²N, τ log²N]` (`IsVlasovCharacteristic.dist_le_stab`, `field_lipschitz_of_vpBounds`
and boundedness of `E_t`: the group law `comp_aux` turns the shift in the starting time into a
displacement of size `O(|s|)`); (iii) `u ↦ r₀²(r₀²+|u|²)^{-3/2}` is Lipschitz, so the integral
`Iint` is Lipschitz (finite interval, `e^{-|σ|/τ} ≤ 1`), `x ↦ x/(1+x)` is Lipschitz on `[0,∞)`,
and `(1+|x-x'|²/m²)^{-2}` is Lipschitz; sum over the `N-1` terms. -/
theorem rowH_flow_lipschitz {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {N : ℕ} (hN : 2 ≤ N) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (Z : Config N) (i : Fin N) :
    ∃ L δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s| < δ →
      |c.rowH N (t + s) (Φ s Z) i - c.rowH N t Z i| ≤ L * |s| := by
  sorry

/-- Markov bound for the velocity tail from the exponential moment (`VPBounds.exp_moment`). -/
theorem vlasovMeasure_vel_tail_le {ω : ℝ} {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (h : VPBounds ω f t c' C) (hc' : 0 < c') (R : ℝ) :
    vlasovMeasure f t {z | R < ‖z.2‖} ≤ ENNReal.ofReal (Real.exp (-(c' * R)) * C) := by
  have hmeas : MeasurableSet {z : Phase | R < ‖z.2‖} :=
    measurableSet_lt measurable_const (measurable_snd.norm)
  unfold vlasovMeasure
  rw [withDensity_apply _ hmeas]
  calc ∫⁻ z in {z : Phase | R < ‖z.2‖}, ENNReal.ofReal (f t z)
      ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (-(c' * R))) *
          ENNReal.ofReal (Real.exp (c' * ‖z.2‖) * f t z) := by
        rw [← lintegral_indicator hmeas]
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ {z : Phase | R < ‖z.2‖}
        · rw [Set.indicator_of_mem hz, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ Real.exp (-(c' * R)) * Real.exp (c' * ‖z.2‖) := by
            rw [← Real.exp_add]; apply Real.one_le_exp
            have : R < ‖z.2‖ := hz
            nlinarith
          have := h.pos z
          nlinarith
        · rw [Set.indicator_of_notMem hz]; exact bot_le
    _ = ENNReal.ofReal (Real.exp (-(c' * R))) *
          ∫⁻ z, ENNReal.ofReal (Real.exp (c' * ‖z.2‖) * f t z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (-(c' * R))) * ENNReal.ofReal C :=
        mul_le_mul' le_rfl h.exp_moment
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- **Velocity tail** (first clause of A.S4.14): "with parameter `A` we have `max_i |v_i| ≲_A p`
by the exponential moment" (`VPBounds.exp_moment`, Markov, union over `i`, `log N ≤ 8p`). -/
theorem velocity_tail_exceptional :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A : ℝ, 1 ≤ A → ∃ C_A : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t) {Z | ¬ ∀ i, ‖(Z i).2‖ ≤ C_A * pScale N} := by
  intro χ hχ ω hω T hT c' hc' C Ψ A hA
  set K : ℝ := Real.log (max C 1) with hK
  have hK0 : 0 ≤ K := Real.log_nonneg (le_max_right _ _)
  refine ⟨(A + 8 + K) / c', 1, ?_⟩
  intro N hN c hc t ht
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb := hc.2.2.bounds t hmem
  have hprob := vlasovMeasure_isProbability hb
  have hp1 := one_le_pScale hN
  have hlog := log_le_eight_mul_pScale hN
  set R := (A + 8 + K) / c' * pScale N with hR
  have hset : {Z : Config N | ¬ ∀ i, ‖(Z i).2‖ ≤ R} = ⋃ i : Fin N,
      (fun Z : Config N => Z i) ⁻¹' {z : Phase | R < ‖z.2‖} := by
    ext Z; simp
  unfold ParamExceptional
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  have hone : ∀ i : Fin N, Measure.pi (fun _ : Fin N => vlasovMeasure c.f t)
      ((fun Z : Config N => Z i) ⁻¹' {z : Phase | R < ‖z.2‖}) =
      vlasovMeasure c.f t {z | R < ‖z.2‖} := fun i =>
    (measurePreserving_eval (fun _ : Fin N => vlasovMeasure c.f t) i).measure_preimage
      (measurableSet_lt measurable_const measurable_snd.norm).nullMeasurableSet
  simp only [hone]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (mul_le_mul' le_rfl (vlasovMeasure_vel_tail_le hb hc' R)).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hNpos.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hCK : C ≤ Real.exp K := by
    rw [hK, Real.exp_log (lt_of_lt_of_le one_pos (le_max_right _ _))]; exact le_max_left _ _
  have hNe : (N : ℝ) = Real.exp (Real.log N) := (Real.exp_log hNpos).symm
  have hcR : c' * R = (A + 8 + K) * pScale N := by rw [hR]; field_simp
  have hexp : (N : ℝ) * (Real.exp (-(c' * R)) * Real.exp K) ≤ Real.exp (-(A * pScale N)) := by
    rw [hNe, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hcR]
    nlinarith [mul_nonneg hK0 (sub_nonneg.2 hp1)]
  calc (N : ℝ) * (Real.exp (-(c' * R)) * C) ≤ N * (Real.exp (-(c' * R)) * Real.exp K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hCK (Real.exp_pos _).le) hNpos.le
    _ ≤ _ := hexp

/-- **Derivative of the weights on the velocity-good event** (second clause of A.S4.14).
Hint: `w_i = χ(D₀⁻¹ ∑_{k≠i} H_{ik})`, `χ ∈ C²`; `s ↦ H_{ik}(t+s, Φ_s Z)`: `H = I/(1+I) + (1+|x-x'|²/m²)^{-2}`.
(i) Time translation of `I` (the characteristic through `Φ_s Z` at time `t+s` re-based at time
`t`): `d/ds` of the window `[-τ log²N, τ log²N]` of `e^{-|σ|/τ} r₀² (r₀²+|R_σ|²)^{-3/2}`
integrates by parts in `σ` and costs `O(I/τ)` plus `e^{-log²N}` endpoint terms; (ii) velocity
derivative of `R_σ` is `≤ C σ ≤ C τ log²N`, giving `|∂_v I| ≲ τ log²N I / r₀`; the particle moves
with velocity `≲ p` (hypothesis) and acceleration `≲ ΔF`-row (`force_row_bound`, `eq:force`:
`∑_k (|C_ik|+|C_ki|) ≲ pM` with parameter `A`); (iii) spatial term of the second part of `H`
has gradient `≲ 1/m` times relative velocity `≲ p`; (iv) `∑_k I_{ik} ≲ D₀ log N` on the event
`w_i > 0` (`Hvisit_row_le`), so after dividing by `D₀`, `|d| ≲ (log N)^κ (τ⁻¹ + τ p M/r₀ + p/m)`.
Existence of the derivative: `H`, hence `w_i`, is `C¹` along the flow since `I` is a smooth
integral of `φ`, which is `C¹` in the starting time/point (`E ∈ C²_b`), and `x ↦ x/(1+x)`. -/
theorem weight_deriv_bound_on_good :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ Cv : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ C_A κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | (∀ i, ‖(Z i).2‖ ≤ Cv * pScale N) ∧
          ¬ ∀ i, ∃ d : ℝ, HasDNDerivAt Φ (fun s Z => c.weight N s Z i) t Z d ∧
            |d| ≤ C_A * Real.log N ^ κ *
              ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N +
                pScale N / mScale N)} := by
  sorry

/-- **Derivative of the weights** (A.S4.14; R4.4.14): the union of the velocity-tail event
(`velocity_tail_exceptional`) and the derivative event on the velocity-good set
(`weight_deriv_bound_on_good`), each with parameter `A + 1`. -/
theorem DN_weight_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A : ℝ, 1 ≤ A → ∃ C_A κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | ¬ ((∀ i, ‖(Z i).2‖ ≤ C_A * pScale N) ∧
          ∀ i, ∃ d : ℝ, HasDNDerivAt Φ (fun s Z => c.weight N s Z i) t Z d ∧
            |d| ≤ C_A * Real.log N ^ κ *
              ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N +
                pScale N / mScale N))} := by
  intro χ hχ ω hω T hT c' hc' C Ψ A hA
  obtain ⟨Ca, Na, ha⟩ := velocity_tail_exceptional χ hχ ω hω T hT c' hc' C Ψ (A + 1) (by linarith)
  obtain ⟨Cb, κ, Nb, hb⟩ := weight_deriv_bound_on_good χ hχ ω hω T hT c' hc' C Ψ Ca (A + 1)
    (by linarith)
  refine ⟨max Ca Cb, κ, max (max Na Nb) 1, ?_⟩
  intro N hN c hc Φ hΦ t ht
  have hNa : Na ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNb : Nb ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have h1 := ha N hNa c hc t ht
  have h2 := hb N hNb c hc Φ hΦ t ht
  have hp1 : (1 : ℝ) ≤ pScale N := one_le_pScale hN1
  unfold ParamExceptional at h1 h2 ⊢
  have htwo : ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) +
      ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) ≤
      ENNReal.ofReal (Real.exp (-(A * pScale N))) := by
    have h0 := (Real.exp_pos (-((A + 1) * pScale N))).le
    rw [← ENNReal.ofReal_add h0 h0]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : Real.exp (-((A + 1) * pScale N)) =
        Real.exp (-(A * pScale N)) * Real.exp (-pScale N) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : Real.exp (-pScale N) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-1 : ℝ) * 2 ≤ 1 := by
      rw [Real.exp_neg]; rw [inv_mul_le_iff₀ (Real.exp_pos 1)]; linarith
    rw [e]
    nlinarith [Real.exp_pos (-(A * pScale N)), Real.exp_pos (-pScale N)]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans ((add_le_add h1 h2).trans htwo))
  intro Z hZ
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
  obtain ⟨h1', h2'⟩ := hcon
  apply hZ
  refine ⟨fun i => (h1' i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)), ?_⟩
  intro i
  have h2'' : ∀ i, ∃ d : ℝ, HasDNDerivAt Φ (fun s Z => c.weight N s Z i) t Z d ∧
      |d| ≤ Cb * Real.log N ^ κ *
        ((tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N + pScale N / mScale N) := by
    by_contra hB
    exact h2' ⟨h1', hB⟩
  obtain ⟨d, hd, hdb⟩ := h2'' i
  refine ⟨d, hd, hdb.trans ?_⟩
  have hL : 0 ≤ Real.log N ^ κ := Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hN1)) _
  have hP : 0 ≤ (tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N + pScale N / mScale N := by
    have := tauScale_pos hN1; have := r0Scale_pos hN1; have := mScale_pos hN1
    have := one_le_Mscale hN1
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hL) hP

/-- `𝔇_N w_i = 0` where `w_i ∈ {0, 1}` (`χ' = 0` on `(-∞,1] ∪ [2,∞)`; A.S4.14, A.S4.23). -/
theorem DN_weight_eq_zero :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 2 ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N, ∀ i, (c.weight N t Z i = 0 ∨ c.weight N t Z i = 1) →
      HasDNDerivAt Φ (fun s Z => c.weight N s Z i) t Z 0 := by
  intro χ hχ ω hω T hT c' hc' C Ψ N hN c hc Φ hΦ t ht Z i hw
  obtain ⟨L, δ, hδ, hL⟩ := rowH_flow_lipschitz hχ hω hN hc hΦ ht Z i
  have hD : 0 < D0Scale N := by
    unfold D0Scale; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hg := hasDerivAt_profile_comp_flat hχ (fun s => c.rowH N (t + s) (Φ s Z) i)
    (D0Scale N)⁻¹⁻¹ L δ hδ (fun s hs => by simpa [hΦ.zero] using hL s hs) (by
      simpa [AvgCtx.weight, hc.1, hΦ.zero] using hw)
  unfold HasDNDerivAt
  simpa [AvgCtx.weight, hc.1, inv_inv] using hg

end CoulombCutoff
