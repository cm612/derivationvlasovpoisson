module

public import CoulombCutoff.Short.S4Average.TwoTime
public import CoulombCutoff.Short.S4Average.CapsLip
public import CoulombCutoff.Short.S4Average.Gamma
public import CoulombCutoff.Short.S3Product.ForceRows

/-!
# Support for the one-partner terms (`j = k` in `eq:last`)

Support file of `CommonLabel.lean` (node A.S4.17; rev4 L667-690).
(i) `gP_fine_bound`: "differentiating `eq:primitive` costs `k_2(s) + s k_3(s)` inside the integral,
up to `C/N`": `|g^τ_{zz'}| ≤ (K + 1) N⁻¹ ∫_0^τ (A₁ k_2(s) + A₂ s k_3(s)) ds + C τ²/N`, with
`k_a(s) = (ε + |R_s|)^{-a}` (`AvgCtx.kFine`) and `K + 1 ≲ log N` shells.  Per shell the bound is
`caps_g_lip_fine`, the local Lipschitz bound of `caps_g_lip_explicit` with the time weight kept
inside the integral (`|∂_v x_s| ≤ 2 s`), and `r_k^{-b} ≤ 4^b (ε + |R_s|)^{-b}` on the visits.
(ii) `single_time_integral_le`: `∫ k_b(σ) dμ ≲ log N` for `b ≤ 3`, by the dyadic layers of
`TwoTime.lean` (the projections "cost at most a constant by spatial integration").
(iii) `AvgCtx.cPair`: the pair function with `C_{ij} = cPair(z_i, z_j)`, `|C_{ij}| ≤ N⁻¹ (4 k_2(0) + 2|C|)`.
(iv) `lintegral_pi_pair`: the `ℝ≥0∞` form of `integral_pi_pair`.
(v) `kFine_weight_integral_le`: for each `s ∈ [0, τ]`, `∫ F(s) (4 k_2(0) + 2|C|) dμ_t ≲
(log N)² (ε + s)⁻¹` (`two_time_integral_le_nat` for `k_2(0) k_a(s)`, `s (ε+s)^{-2} ≤ (ε+s)^{-1}`);
`kFine_weight_lintegral_le`: Tonelli in `(z', s)` and `∫_0^τ (ε + s)⁻¹ ds ≤ 2 log N`, i.e. the
paper's `∫_0^τ (1/(ε+s) + s/(ε+s)²) ds` "up to logarithms".
(vi) `pair_lintegral_le`, `pair_sum_lintegral_le`: `E ∑_{i≠j} |g^τ_{ij}| |C_{ij}| ≤ C (log N)⁴`.
(vii) `ratio_pow_le_exp`: the end of `exp_event_le` for an arbitrary expectation.
Differs from the paper: the paper's "up to `C/N`" is the centring cost `8 C_c τ²/N` and the factor
`K + 1 ≲ log N` comes from bounding each shell by the full `k_a` (no geometric sum); the
expectation is `≲ (log N)⁴` (the paper: `≲ 1` up to logarithms).

Main declarations: `AvgCtx.kFine`, `caps_g_lip_fine`, `gP_fine_bound`, `single_time_integral_le`,
`AvgCtx.cPair`, `lintegral_pi_pair`, `kFine_weight_lintegral_le`, `pair_sum_lintegral_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The integrand `F(s) = A₁ k_2(s) + A₂ s k_3(s)`, `k_a(s) = (ε + |R_s|)^{-a}`. -/
noncomputable def AvgCtx.kFine (c : AvgCtx) (N : ℕ) (A₁ A₂ t s : ℝ) (z z' : Phase) : ℝ :=
  A₁ * ((shortCutoff N + ‖c.relPos t s z z'‖) ^ 2)⁻¹ +
    A₂ * s * ((shortCutoff N + ‖c.relPos t s z z'‖) ^ 3)⁻¹

/-- `kFine ≥ 0` for nonnegative weights and `s ≥ 0`. -/
theorem AvgCtx.kFine_nonneg (c : AvgCtx) {N : ℕ} (hN : 1 ≤ N) {A₁ A₂ t s : ℝ} (h₁ : 0 ≤ A₁)
    (h₂ : 0 ≤ A₂) (hs : 0 ≤ s) (z z' : Phase) : 0 ≤ c.kFine N A₁ A₂ t s z z' := by
  have := shortCutoff_pos hN
  unfold AvgCtx.kFine; positivity

/-- `s ↦ kFine(s)` is continuous (continuity of the flow in time). -/
theorem AvgCtx.continuous_kFine {c : AvgCtx} {T c' C Ψ : ℝ} (adm : c.Admissible T c' C Ψ)
    {N : ℕ} (hN : 1 ≤ N) (A₁ A₂ t : ℝ) (z z' : Phase) :
    Continuous (fun s => c.kFine N A₁ A₂ t s z z') := by
  have hε := shortCutoff_pos hN
  have hR : Continuous fun s => ‖c.relPos t s z z'‖ :=
    ((continuous_fst.comp (AvgCtx.continuous_pathAt adm t z)).sub
      (continuous_fst.comp (AvgCtx.continuous_pathAt adm t z'))).norm
  have hpos : ∀ s, shortCutoff N + ‖c.relPos t s z z'‖ ≠ 0 := fun s => by positivity
  have h1 : Continuous fun s => shortCutoff N + ‖c.relPos t s z z'‖ := continuous_const.add hR
  have h2 : Continuous fun s => ((shortCutoff N + ‖c.relPos t s z z'‖) ^ 2)⁻¹ :=
    Continuous.inv₀ (h1.pow 2) fun s => pow_ne_zero 2 (hpos s)
  have h3 : Continuous fun s => ((shortCutoff N + ‖c.relPos t s z z'‖) ^ 3)⁻¹ :=
    Continuous.inv₀ (h1.pow 3) fun s => pow_ne_zero 3 (hpos s)
  unfold AvgCtx.kFine
  exact (continuous_const.mul h2).add ((continuous_const.mul continuous_id).mul h3)

/-- A shell visit bounds the shell scale: `|R| ≤ 3 r`, `ε ≤ r` give `r^{-b} ≤ 4^b (ε + |R|)^{-b}`. -/
theorem shell_inv_pow_le {ε r ρ : ℝ} (hε : 0 < ε) (hr : ε ≤ r) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 3 * r)
    (b : ℕ) : (r ^ b)⁻¹ ≤ 4 ^ b * ((ε + ρ) ^ b)⁻¹ := by
  have hr0 : 0 < r := hε.trans_le hr
  have e : (r ^ b)⁻¹ = 4 ^ b * (((4 * r)) ^ b)⁻¹ := by
    rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [e]
  gcongr
  linarith

/-- **Fine local Lipschitz bound** of the uncentred shell primitive (`l = τ`) in the first velocity,
with the time weight kept inside the integral ("differentiating `eq:primitive` costs
`k_2(s) + s k_3(s)`"): `‖P_k(z.1, v) - P_k(z)‖ ≤ N⁻¹ (∫_0^τ F) ‖v - z.2‖`, `F = kFine` with
`A₁ = 128 |Ψ|`, `A₂ = 256 L_Q |Ψ|`.  The proof is that of `caps_g_lip_explicit`, with
`|x_s(v) - x_s(v₀)| ≤ 2 s |v - v₀|` (`pathAt_sub_le_of_vel` on `[0, s]`) in place of `2 l |v - v₀|`
and `r_k^{-b} ≤ 4^b (ε + |R_s|)^{-b}` on visits (`shell_inv_pow_le`). -/
theorem caps_g_lip_fine :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx,
    c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      ∀ᶠ v in nhds z.2,
          ‖c.primPUncQ (c.shellKernel N k) N (tauScale N) t (z.1, v) z' -
              c.primPUncQ (c.shellKernel N k) N (tauScale N) t (z.1, z.2) z'‖ ≤
            (N : ℝ)⁻¹ * (∫ s in (0 : ℝ)..tauScale N,
              c.kFine N (128 * |Ψ|) (256 * lipConst χ * |Ψ|) t s z z') * ‖v - z.2‖ := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨hLQ0, hLQ⟩ := lipConst_spec hχ
  set LQ := lipConst χ with hLQdef
  obtain ⟨N₄, hN₄⟩ := tauScale_eventually_le (1 / (4 * (|C| + 1))) (by positivity)
  refine ⟨max N₄ 1, ?_⟩
  intro N hN c hc t ht k hk z z'
  have hΛ0 : 0 ≤ |Ψ| := abs_nonneg _
  have hN4 : N₄ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hc1, hc2, adm⟩ := hc
  set l := tauScale N with hldef
  have hl0 : 0 < l := tauScale_pos hN1
  have hl1 : l ≤ 1 := tauScale_le_one hN1
  have hLl : |C| * l ^ 2 ≤ 1 / 4 := by
    have h1 : l ≤ 1 / (4 * (|C| + 1)) := hN₄ N hN4
    rw [le_div_iff₀ (by positivity)] at h1
    have : 0 ≤ |C| := abs_nonneg _
    have : l ^ 2 ≤ l := by nlinarith
    nlinarith
  have hε := shortCutoff_pos hN1
  set r := shellScale N k with hr
  have hr0 : 0 < r := shellScale_pos hN1 k
  have hεr : shortCutoff N ≤ r := by
    rw [hr]; unfold shellScale
    exact le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
  have hQb : ∀ x, ‖c.shellKernel N k x‖ ≤ 4 / r ^ 2 := shellKernel_norm_le hχ hc1 hω hc2 hN1 k
  have hQl : ∀ x y, ‖c.shellKernel N k x - c.shellKernel N k y‖ ≤ LQ / r ^ 3 * ‖x - y‖ :=
    hLQ c hc1 ω hω hc2 N hN1 k hk
  have hQc : Continuous (c.shellKernel N k) :=
    (LipschitzWith.of_dist_le' (K := LQ / r ^ 3) (fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact hQl x y)).continuous
  set W : ℝ := 2 * |Ψ| with hW
  have hW0 : 0 ≤ W := by positivity
  -- `ψ` along the paths
  have hψW : ∀ s ∈ Set.Icc (0 : ℝ) l,
      ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤ W := by
    intro s hs
    have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have a1 := adm.psi.bound _ hmem (c.pathAt t s z)
    have a2 := adm.psi.bound _ hmem (c.pathAt t s z')
    have := norm_sub_le (c.ψ (t + s) (c.pathAt t s z)) (c.ψ (t + s) (c.pathAt t s z'))
    have : Ψ ≤ |Ψ| := le_abs_self _
    rw [hW]; linarith
  have hball : Metric.ball z.2 (r / 2) ∈ nhds z.2 := Metric.ball_mem_nhds _ (by positivity)
  refine Filter.eventually_of_mem hball (fun v hv => ?_)
  have hvd : ‖v - z.2‖ ≤ r / 2 := by rw [Metric.mem_ball, dist_eq_norm] at hv; exact hv.le
  have hd0 : 0 ≤ ‖v - z.2‖ := norm_nonneg _
  rw [Prod.mk.eta]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Phase → ℝ, ∀ s w, G s w =
      hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s w) (c.pathAt t s z') := ⟨_, fun _ _ => rfl⟩
  have hpd : ∀ s ∈ Set.Icc (0 : ℝ) l,
      ‖(c.pathAt t s (z.1, v)).1 - (c.pathAt t s z).1‖ ≤ 2 * s * ‖v - z.2‖ ∧
      ‖(c.pathAt t s (z.1, v)).2 - (c.pathAt t s z).2‖ ≤ 2 * ‖v - z.2‖ := by
    intro s hs
    have hLs : |C| * s ^ 2 ≤ 1 / 4 := by
      have : s ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hs.1 hs.2 2
      have : |C| * s ^ 2 ≤ |C| * l ^ 2 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      linarith
    have := AvgCtx.pathAt_sub_le_of_vel adm ht hs.1 (hs.2.trans hl1) hLs z.1 v z.2
      ⟨hs.1, le_rfl⟩
    rwa [Prod.mk.eta] at this
  set F : ℝ → ℝ := fun s => c.kFine N (128 * |Ψ|) (256 * LQ * |Ψ|) t s z z' with hF
  have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) l,
      ‖(1 - s / l) * G s (z.1, v) - (1 - s / l) * G s z‖ ≤ F s * ‖v - z.2‖ := by
    intro s hs'
    have hs : s ∈ Set.Icc (0 : ℝ) l := ⟨hs'.1.le, hs'.2⟩
    obtain ⟨hp1, hp2⟩ := hpd s hs
    have h2l : 2 * s * ‖v - z.2‖ ≤ r := by
      have : s ≤ 1 := hs.2.trans hl1
      nlinarith
    have hcoef : |1 - s / l| ≤ 1 := by
      rw [abs_le]
      have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
      have : 0 ≤ s / l := div_nonneg hs.1 hl0.le
      constructor <;> linarith
    have hF0 : 0 ≤ F s := AvgCtx.kFine_nonneg c hN1 (by positivity) (by positivity) hs.1 z z'
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hG, hG]
    by_cases hsS : ‖(c.pathAt t s z).1 - (c.pathAt t s z').1‖ ≤ 3 * r
    · have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
        ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
      have t1 : ‖c.ψ (t + s) (c.pathAt t s (z.1, v)) - c.ψ (t + s) (c.pathAt t s z)‖ ≤
          |Ψ| * (2 * ‖v - z.2‖) := by
        refine (psi_lipschitz adm.psi hmem _ _).trans (mul_le_mul_of_nonneg_left ?_ hΛ0)
        rw [Prod.norm_def]
        refine max_le ?_ hp2
        have : 2 * s * ‖v - z.2‖ ≤ 2 * ‖v - z.2‖ := by
          have : s ≤ 1 := hs.2.trans hl1
          nlinarith
        exact hp1.trans this
      have t2 := hψW s hs
      have t3 := hQb ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1)
      have t4 := hQl ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1)
        ((c.pathAt t s z).1 - (c.pathAt t s z').1)
      have hRR : (c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1 -
          ((c.pathAt t s z).1 - (c.pathAt t s z').1) =
          (c.pathAt t s (z.1, v)).1 - (c.pathAt t s z).1 := by abel
      rw [hRR] at t4
      have t5 : LQ / r ^ 3 * ‖(c.pathAt t s (z.1, v)).1 - (c.pathAt t s z).1‖ ≤
          LQ / r ^ 3 * (2 * s * ‖v - z.2‖) :=
        mul_le_mul_of_nonneg_left hp1 (div_nonneg hLQ0 (by positivity))
      have hbound : |hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s (z.1, v)) (c.pathAt t s z') -
          hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s z) (c.pathAt t s z')| ≤
          (8 * |Ψ| * (r ^ 2)⁻¹ + 4 * LQ * |Ψ| * s * (r ^ 3)⁻¹) * ‖v - z.2‖ := by
        rw [hQ_sub_first]
        refine (abs_add_le _ _).trans ?_
        have e1 := abs_real_inner_le_norm
          (c.ψ (t + s) (c.pathAt t s (z.1, v)) - c.ψ (t + s) (c.pathAt t s z))
          (c.shellKernel N k ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1))
        have e2 := abs_real_inner_le_norm
          (c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z'))
          (c.shellKernel N k ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1) -
            c.shellKernel N k ((c.pathAt t s z).1 - (c.pathAt t s z').1))
        have f1 := mul_le_mul t1 t3 (norm_nonneg _) (by positivity)
        have f2 := mul_le_mul t2 (t4.trans t5) (norm_nonneg _) hW0
        have : |Ψ| * (2 * ‖v - z.2‖) * (4 / r ^ 2) + W * (LQ / r ^ 3 * (2 * s * ‖v - z.2‖)) =
            (8 * |Ψ| * (r ^ 2)⁻¹ + 4 * LQ * |Ψ| * s * (r ^ 3)⁻¹) * ‖v - z.2‖ := by
          rw [hW]; field_simp; ring
        linarith
      have hk2 := shell_inv_pow_le hε hεr (norm_nonneg _) hsS 2
      have hk3 := shell_inv_pow_le hε hεr (norm_nonneg _) hsS 3
      have hFle : 8 * |Ψ| * (r ^ 2)⁻¹ + 4 * LQ * |Ψ| * s * (r ^ 3)⁻¹ ≤ F s := by
        simp only [hF, AvgCtx.kFine, AvgCtx.relPos]
        have g1 : 8 * |Ψ| * (r ^ 2)⁻¹ ≤ 8 * |Ψ| * (4 ^ 2 *
            ((shortCutoff N + ‖(c.pathAt t s z).1 - (c.pathAt t s z').1‖) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hk2 (by positivity)
        have g2 : 4 * LQ * |Ψ| * s * (r ^ 3)⁻¹ ≤ 4 * LQ * |Ψ| * s * (4 ^ 3 *
            ((shortCutoff N + ‖(c.pathAt t s z).1 - (c.pathAt t s z').1‖) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left hk3 (by have := hs.1; positivity)
        nlinarith
      calc |1 - s / l| * |_| ≤ 1 * ((8 * |Ψ| * (r ^ 2)⁻¹ + 4 * LQ * |Ψ| * s * (r ^ 3)⁻¹) *
            ‖v - z.2‖) := mul_le_mul hcoef hbound (abs_nonneg _) zero_le_one
        _ ≤ F s * ‖v - z.2‖ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hFle hd0
    · have hfar : 3 * r < ‖(c.pathAt t s z).1 - (c.pathAt t s z').1‖ := not_le.1 hsS
      have hfar' : 2 * r < ‖(c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1‖ := by
        have h1 := norm_sub_norm_le ((c.pathAt t s z).1 - (c.pathAt t s z').1)
          ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1)
        have e : ‖(c.pathAt t s z).1 - (c.pathAt t s z').1 -
            ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1)‖ =
            ‖(c.pathAt t s (z.1, v)).1 - (c.pathAt t s z).1‖ := by
          rw [← norm_neg]; congr 1; abel
        linarith
      have q1 := (shellKernel_le hχ hc1 hω hc2 hN1 k _).2 hfar'
      have q2 := (shellKernel_le hχ hc1 hω hc2 hN1 k _).2
        (by linarith : 2 * r < ‖(c.pathAt t s z).1 - (c.pathAt t s z').1‖)
      simp only [hQ, q1, q2, inner_zero_right, sub_self, abs_zero, mul_zero]
      exact mul_nonneg hF0 hd0
  have hint1 : IntervalIntegrable (fun s => (1 - s / l) * G s (z.1, v)) volume 0 l := by
    simp only [hG]; exact AvgCtx.intervalIntegrable_hQ_path adm ht hl0.le hl1 hQc _ z'
  have hint2 : IntervalIntegrable (fun s => (1 - s / l) * G s z) volume 0 l := by
    simp only [hG]; exact AvgCtx.intervalIntegrable_hQ_path adm ht hl0.le hl1 hQc _ z'
  have hFi : IntervalIntegrable (fun s => F s * ‖v - z.2‖) volume 0 l :=
    ((AvgCtx.continuous_kFine adm hN1 _ _ t z z').mul continuous_const).intervalIntegrable _ _
  have hmain := intervalIntegral.norm_integral_le_of_norm_le hl0.le
    (ae_of_all _ fun s hs => hpt s hs) hFi
  have e : c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z' -
      c.primPUncQ (c.shellKernel N k) N l t z z' =
      (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, ((1 - s / l) * G s (z.1, v) - (1 - s / l) * G s z) := by
    rw [intervalIntegral.integral_sub hint1 hint2]
    simp only [AvgCtx.primPUncQ, hG]
    ring
  rw [e, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNpos)]
  rw [intervalIntegral.integral_mul_const] at hmain
  calc (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, ((1 - s / l) * G s (z.1, v) - (1 - s / l) * G s z)‖ ≤
        (N : ℝ)⁻¹ * ((∫ s in (0 : ℝ)..l, F s) * ‖v - z.2‖) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

/-- **Pointwise bound of `g^τ` by the time integral** ("differentiating `eq:primitive` costs
`k_2(s) + s k_3(s)` inside the integral, up to `C/N`"):
`‖g^τ_{zz'}‖ ≤ (K + 1) N⁻¹ ∫_0^τ F + 8 C_c τ² / N`, `K + 1` the number of shells.  Proof: as
`gP_sup_bound` (`norm_gradient_le_of_lip`, shells by `primPB_eq_sum`), with `caps_g_lip_fine` for
the uncentred parts and `caps_centre_grad_lip` for the centring. -/
theorem gP_fine_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      ‖c.gP N (tauScale N) t z z'‖ ≤
        ((shellCount N : ℝ) + 1) * ((N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..tauScale N,
          c.kFine N (128 * |Ψ|) (256 * lipConst χ * |Ψ|) t s z z') +
        8 * centreConst c' C Ψ * tauScale N ^ 2 * (N : ℝ)⁻¹ := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₁, hlip⟩ := caps_g_lip_fine χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₂, hCG⟩ := caps_centre_grad_lip χ hχ ω hω T hT c' hc' C Ψ
  have hCG0 : 0 ≤ centreConst c' C Ψ := by
    unfold centreConst; have := (centreLip_spec (C := C) hc').1; positivity
  refine ⟨max (max N₁ N₂) 1, ?_⟩
  intro N hN c hc t ht z z'
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2' : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hl : tauScale N = mScale N ∨ tauScale N = tauScale N := Or.inr rfl
  have hl0 := tauScale_pos hN1
  have hl1 := tauScale_le_one hN1
  set τ := tauScale N with hτ
  have hsum := AvgCtx.primPB_eq_sum hχ hω hc hN1 ht hl0 hl1
  set K := Finset.range (shellCount N + 1) with hK
  set I : ℝ := ∫ s in (0 : ℝ)..τ, c.kFine N (128 * |Ψ|) (256 * lipConst χ * |Ψ|) t s z z' with hI
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hl0.le fun s hs =>
    AvgCtx.kFine_nonneg c hN1 (by positivity)
      (by have := (lipConst_spec hχ).1; positivity) hs.1 z z'
  set L : ℝ := ∑ k ∈ K, ((N : ℝ)⁻¹ * I + centreConst c' C Ψ * τ * shellScale N k / N) with hL
  have hL0 : 0 ≤ L := by
    refine Finset.sum_nonneg fun k hk => add_nonneg (by positivity) ?_
    have := shellScale_pos hN1 k
    positivity
  have hLip : ∀ k ∈ K, ∀ᶠ v in nhds z.2,
      ‖c.primPUncQ (c.shellKernel N k) N τ t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N τ t (z.1, z.2) z'‖ ≤
        (N : ℝ)⁻¹ * I * ‖v - z.2‖ := by
    intro k hk
    exact hlip N hN1' c hc t ht k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) z z'
  have hev := (Filter.eventually_all_finset K).2 hLip
  have hmain : ‖c.gP N τ t z z'‖ ≤ L := by
    unfold AvgCtx.gP gradV
    refine norm_gradient_le_of_lip hL0 ?_
    filter_upwards [hev] with v hv
    rw [Prod.mk.eta, (hsum (z.1, v) z').1, (hsum z z').1, ← Finset.sum_sub_distrib]
    rw [hL, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 := hv k hk
    have h2 := hCG N hN2' c hc t ht τ hl k hk' z z' v
    have e : c.primPQ (c.shellKernel N k) N τ t (z.1, v) z' -
          c.primPQ (c.shellKernel N k) N τ t z z' =
        (c.primPUncQ (c.shellKernel N k) N τ t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N τ t z z') +
        ((c.primPQ (c.shellKernel N k) N τ t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N τ t (z.1, v) z') -
        (c.primPQ (c.shellKernel N k) N τ t z z' -
          c.primPUncQ (c.shellKernel N k) N τ t z z')) := by ring
    rw [e]
    rw [Prod.mk.eta] at h1
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add h1 h2
  refine hmain.trans ?_
  have hS2 := shellScale_sum_le hN1
  rw [hL, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  have e2 : ∑ k ∈ K, centreConst c' C Ψ * τ * shellScale N k / N =
      centreConst c' C Ψ * τ * (N : ℝ)⁻¹ * ∑ k ∈ K, shellScale N k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv]; ring
  rw [e2]
  have : centreConst c' C Ψ * τ * (N : ℝ)⁻¹ * ∑ k ∈ K, shellScale N k ≤
      centreConst c' C Ψ * τ * (N : ℝ)⁻¹ * (8 * τ) :=
    mul_le_mul_of_nonneg_left hS2 (by positivity)
  nlinarith


/-- **One dyadic variable**: `∫ (ε + B)^{-b} dμ ≤ ∑_{j ≤ J} 2^b r_j^{-b} μ{B ≤ r_j} + 1`
(`dyadic_inv_pow_le` integrated). -/
theorem integral_dyadic_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {B : α → ℝ} (hBm : Measurable B) (hB0 : ∀ x, 0 ≤ B x) {ε : ℝ}
    (hε : 0 < ε) (b J : ℕ) (hJ : 1 ≤ 2 ^ J * ε) :
    ∫ x, ((ε + B x) ^ b)⁻¹ ∂μ ≤
      ∑ j ∈ Finset.range (J + 1), 2 ^ b * ((2 ^ j * ε) ^ b)⁻¹ * μ.real {x | B x ≤ 2 ^ j * ε} + 1 := by
  classical
  set R := Finset.range (J + 1) with hR
  set a : ℕ → ℝ := fun j => 2 ^ b * ((2 ^ j * ε) ^ b)⁻¹ with ha
  set G : ℕ → Set α := fun j => {x | B x ≤ 2 ^ j * ε} with hG
  have hGm : ∀ j, MeasurableSet (G j) := fun j => measurableSet_le hBm measurable_const
  have hI : ∀ j ∈ R, Integrable (fun x => a j * (G j).indicator (1 : α → ℝ) x) μ :=
    fun j _ => ((integrable_const (1 : ℝ)).indicator (hGm j)).const_mul _
  have hS : Integrable (fun x => ∑ j ∈ R, a j * (G j).indicator (1 : α → ℝ) x) μ :=
    integrable_finsetSum R hI
  have hgi : Integrable (fun x => ∑ j ∈ R, a j * (G j).indicator (1 : α → ℝ) x + 1) μ :=
    hS.add (integrable_const 1)
  have hpt : ∀ x, ((ε + B x) ^ b)⁻¹ ≤ ∑ j ∈ R, a j * (G j).indicator (1 : α → ℝ) x + 1 := by
    intro x
    refine (dyadic_inv_pow_le hε (hB0 x) b J hJ).trans (le_of_eq ?_)
    congr 1
  calc ∫ x, ((ε + B x) ^ b)⁻¹ ∂μ ≤ ∫ x, (∑ j ∈ R, a j * (G j).indicator (1 : α → ℝ) x + 1) ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) hgi (ae_of_all _ hpt)
        have := hB0 x
        positivity
    _ = _ := by
        rw [integral_add hS (integrable_const 1), integral_finsetSum R hI, integral_const,
          probReal_univ, one_smul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul, integral_indicator_one (hGm j)]

/-- **Single-time integrals** (`b ≤ 3`): `∫ (ε + |R_σ|)^{-b} dμ_t(z') ≤ C_s log N` for
`σ ∈ [0, 1]`, `N ≥ 3` (bounded spatial density via `path_ball_mass`, dyadic layers). -/
theorem single_time_integral_le {c' C : ℝ} (hc' : 0 < c') :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (c : AvgCtx) (T Ψ ω : ℝ), ω ∈ ({1, -1} : Set ℝ) → c.ω = ω →
      c.Admissible T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      ∀ N : ℕ, 3 ≤ N → ∀ b : ℕ, b ≤ 3 → ∀ z : Phase,
        ∫ z', ((shortCutoff N + ‖c.relPos t σ z z'‖) ^ b)⁻¹ ∂(vlasovMeasure c.f t) ≤
          Cs * Real.log N := by
  obtain ⟨Mb, hMb0, hMb⟩ := path_ball_mass (C := C) hc'
  refine ⟨32 * (Mb + 1) + 1, by positivity, ?_⟩
  intro c T Ψ ω hω hω' adm t ht σ hσ N hN3 b hb z
  have hN1 : 1 ≤ N := by omega
  have hε := shortCutoff_pos hN1
  obtain ⟨J, hJ, hJlog⟩ := dyadic_count hN3
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (adm.bounds t htm)
  have hp : Continuous (c.pathAt t σ) :=
    (AvgCtx.continuous_pathAt_joint hω hω' adm t).comp
      (Continuous.prodMk continuous_const continuous_id)
  have hcont : Continuous (fun z' => ‖c.relPos t σ z z'‖) :=
    (continuous_const.sub (continuous_fst.comp hp)).norm
  refine (integral_dyadic_le _ hcont.measurable (fun _ => norm_nonneg _) hε b J hJ).trans ?_
  have hball : ∀ ρ : ℝ, 0 ≤ ρ →
      (vlasovMeasure c.f t).real {x | ‖c.relPos t σ z x‖ ≤ ρ} ≤ Mb * ρ ^ 3 := by
    intro ρ hρ
    have h := hMb c T Ψ ω hω hω' adm t ht σ hσ ((c.pathAt t σ z).1) ρ hρ
    have hset : {x | ‖c.relPos t σ z x‖ ≤ ρ} =
        {w | ‖(c.pathAt t σ w).1 - (c.pathAt t σ z).1‖ ≤ ρ} := by
      ext w; simp only [AvgCtx.relPos, Set.mem_ofPred_eq, norm_sub_rev]
    rw [hset]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hterm : ∀ j : ℕ, 2 ^ b * ((2 ^ j * shortCutoff N) ^ b)⁻¹ *
      (vlasovMeasure c.f t).real {x | ‖c.relPos t σ z x‖ ≤ 2 ^ j * shortCutoff N} ≤
      8 * (Mb + 1) := by
    intro j
    have hr : 0 < 2 ^ j * shortCutoff N := by positivity
    have key := twoTime_single_le b hb hr hMb0 measureReal_nonneg (hball _ hr.le)
      measureReal_le_one
    have h2b : (2 : ℝ) ^ b ≤ 8 := by
      calc (2 : ℝ) ^ b ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hb
        _ = 8 := by norm_num
    have hk0 : 0 ≤ ((2 ^ j * shortCutoff N) ^ b)⁻¹ *
        (vlasovMeasure c.f t).real {x | ‖c.relPos t σ z x‖ ≤ 2 ^ j * shortCutoff N} := by
      have := @measureReal_nonneg _ _ (vlasovMeasure c.f t)
        {x | ‖c.relPos t σ z x‖ ≤ 2 ^ j * shortCutoff N}
      positivity
    rw [mul_assoc]
    exact mul_le_mul h2b key hk0 (by norm_num)
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (J + 1)) => hterm j
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hlog1 : 1 ≤ Real.log N := by
    have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) hN3')
  push_cast at hs
  have hJL : (J : ℝ) + 1 ≤ 4 * Real.log N := hJlog
  have : ((J : ℝ) + 1) * (8 * (Mb + 1)) ≤ 4 * Real.log N * (8 * (Mb + 1)) :=
    mul_le_mul_of_nonneg_right hJL (by positivity)
  nlinarith

/-- The pair function of `C_{ij}`: `N⁻¹ K_ε(x - x') - (N - 1)⁻¹ E_t(x)` (A.S4.17). -/
noncomputable def AvgCtx.cPair (c : AvgCtx) (N : ℕ) (t : ℝ) (z z' : Phase) : Pos :=
  (N : ℝ)⁻¹ • maxCutoffKernel c.ω (shortCutoff N) (z.1 - z'.1) -
    ((N : ℝ) - 1)⁻¹ • selfField c.ω c.f t z.1

/-- `C_{ij} = cPair(z_i, z_j)` for `i ≠ j`. -/
theorem Cik_eq_cPair (c : AvgCtx) {N : ℕ} (t : ℝ) (Z : Config N) {i j : Fin N} (hij : i ≠ j) :
    Cik c.ω c.f t Z i j = c.cPair N t (Z i) (Z j) := by
  simp [Cik, AvgCtx.cPair, hij]

/-- `|C_{ij}| ≤ N⁻¹ (4 (ε + |x - x'|)^{-2} + 2 |C|)` (`|K_ε(x)| ≤ 4 (ε + |x|)^{-2}`, `|E_t| ≤ C`,
`(N - 1)⁻¹ ≤ 2 N⁻¹`). -/
theorem AvgCtx.norm_cPair_le {c : AvgCtx} {ω C : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω)
    {N : ℕ} (hN : 2 ≤ N) {t c' : ℝ} (hb : VPBounds c.ω c.f t c' C) (z z' : Phase) :
    ‖c.cPair N t z z'‖ ≤
      (N : ℝ)⁻¹ * (4 * ((shortCutoff N + ‖z.1 - z'.1‖) ^ 2)⁻¹ + 2 * |C|) := by
  have hN1 : 1 ≤ N := by omega
  have hε := shortCutoff_pos hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hω' : c.ω ∈ ({1, -1} : Set ℝ) := hcω ▸ hω
  set x := z.1 - z'.1
  have hK : ‖maxCutoffKernel c.ω (shortCutoff N) x‖ ≤ 4 * ((shortCutoff N + ‖x‖) ^ 2)⁻¹ := by
    rw [norm_maxCutoffKernel hω']
    have hm : shortCutoff N ≤ max ‖x‖ (shortCutoff N) := le_max_right _ _
    have hx : ‖x‖ ≤ max ‖x‖ (shortCutoff N) := le_max_left _ _
    have hm0 : 0 < max ‖x‖ (shortCutoff N) := lt_of_lt_of_le hε hm
    calc (max ‖x‖ (shortCutoff N) ^ 3)⁻¹ * ‖x‖ ≤
          (max ‖x‖ (shortCutoff N) ^ 3)⁻¹ * max ‖x‖ (shortCutoff N) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 4 * ((2 * max ‖x‖ (shortCutoff N)) ^ 2)⁻¹ := by field_simp; ring
      _ ≤ 4 * ((shortCutoff N + ‖x‖) ^ 2)⁻¹ := by
          gcongr
          linarith
  have hE : ‖selfField c.ω c.f t z.1‖ ≤ |C| := (hb.field_le _).trans (le_abs_self _)
  have hN1' : ((N : ℝ) - 1)⁻¹ ≤ 2 * (N : ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    field_simp
    linarith
  unfold AvgCtx.cPair
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by have : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
                            positivity)]
  have h1 : (N : ℝ)⁻¹ * ‖maxCutoffKernel c.ω (shortCutoff N) x‖ ≤
      (N : ℝ)⁻¹ * (4 * ((shortCutoff N + ‖x‖) ^ 2)⁻¹) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have h2 : ((N : ℝ) - 1)⁻¹ * ‖selfField c.ω c.f t z.1‖ ≤ (2 * (N : ℝ)⁻¹) * |C| :=
    mul_le_mul hN1' hE (norm_nonneg _) (by positivity)
  nlinarith

/-- `cPair` is jointly continuous. -/
theorem AvgCtx.continuous_cPair {c : AvgCtx} {N : ℕ} (hN : 1 ≤ N) {t c' C : ℝ}
    (hb : VPBounds c.ω c.f t c' C) :
    Continuous (fun p : Phase × Phase => c.cPair N t p.1 p.2) := by
  have hK := continuous_maxCutoffKernel c.ω (shortCutoff_pos hN)
  have hE : Continuous (selfField c.ω c.f t) := hb.fieldContDiff.continuous
  have h1 : Continuous (fun p : Phase × Phase => p.1.1 - p.2.1) :=
    (continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)
  have h2 : Continuous (fun p : Phase × Phase => p.1.1) := continuous_fst.comp continuous_fst
  unfold AvgCtx.cPair
  exact ((continuous_const (y := ((N : ℝ)⁻¹))).smul (hK.comp h1)).sub
    ((continuous_const (y := (((N : ℝ) - 1)⁻¹))).smul (hE.comp h2))

/-- `ℝ≥0∞` integral of a function of two distinct coordinates under a product probability
measure (the lower-integral form of `integral_pi_pair`). -/
theorem lintegral_pi_pair {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} {i j : Fin N} (hij : i ≠ j) (F : α → α → ENNReal)
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ W : Fin N → α, F (W i) (W j) ∂(Measure.pi fun _ : Fin N => μ) =
      ∫⁻ x, ∫⁻ y, F x y ∂μ ∂μ := by
  have hind := (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N => μ)
    (X := fun _ => (id : α → α)) (fun _ => aemeasurable_id)).indepFun hij
  have hmap := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1 hind
  have h1 := (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq
  have h2 := (measurePreserving_eval (fun _ : Fin N => μ) j).map_eq
  change Measure.map (fun W : Fin N → α => (W i, W j)) _ =
    Measure.prod (Measure.map (fun W : Fin N → α => W i) _)
      (Measure.map (fun W : Fin N → α => W j) _) at hmap
  rw [h1, h2] at hmap
  have hm : Measurable (fun W : Fin N → α => (W i, W j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have : ∫⁻ W : Fin N → α, F (W i) (W j) ∂(Measure.pi fun _ : Fin N => μ) =
      ∫⁻ p, Function.uncurry F p ∂(Measure.map (fun W : Fin N → α => (W i, W j))
        (Measure.pi fun _ : Fin N => μ)) := by
    rw [lintegral_map hF hm]; rfl
  rw [this, hmap, lintegral_prod _ hF.aemeasurable]
  rfl

/-- `z' ↦ (ε + |R_σ|)^{-b}` is continuous with values in `[0, ε^{-b}]`. -/
theorem AvgCtx.kpow_spec {c : AvgCtx} {T c' C Ψ ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) {ε : ℝ} (hε : 0 < ε) (t σ : ℝ) (b : ℕ)
    (z : Phase) :
    Continuous (fun z' => ((ε + ‖c.relPos t σ z z'‖) ^ b)⁻¹) ∧
      ∀ z', 0 ≤ ((ε + ‖c.relPos t σ z z'‖) ^ b)⁻¹ ∧
        ((ε + ‖c.relPos t σ z z'‖) ^ b)⁻¹ ≤ (ε ^ b)⁻¹ := by
  have hp : Continuous (c.pathAt t σ) :=
    (AvgCtx.continuous_pathAt_joint hω hcω adm t).comp
      (Continuous.prodMk continuous_const continuous_id)
  have hcont : Continuous (fun z' => ‖c.relPos t σ z z'‖) :=
    (continuous_const.sub (continuous_fst.comp hp)).norm
  refine ⟨Continuous.inv₀ ((continuous_const.add hcont).pow b) fun z' =>
      pow_ne_zero b (ne_of_gt (by positivity)),
    fun z' => ⟨by positivity, ?_⟩⟩
  have : ε ≤ ε + ‖c.relPos t σ z z'‖ := le_add_of_nonneg_right (norm_nonneg _)
  gcongr

/-- **Per-time integral of `F(s) · w`**: with `w = 4 k_2(0) + 2|C|` (the bound of `N |C_{ij}|`),
`∫ F(s) w dμ_t ≤ Q (log N)² (ε + s)⁻¹` for `s ∈ [0, τ]` (`two_time_integral_le_nat` for the
products `k_2(0) k_a(s)`, `single_time_integral_le` for the rest, `s (ε + s)^{-2} ≤ (ε + s)^{-1}`). -/
theorem kFine_weight_integral_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ →
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s ∈ Set.Icc (0 : ℝ) (tauScale N), ∀ z : Phase,
      Integrable (fun z' => c.kFine N A₁ A₂ t s z z' *
          (4 * ((shortCutoff N + ‖z.1 - z'.1‖) ^ 2)⁻¹ + 2 * |C|)) (vlasovMeasure c.f t) ∧
      ∫ z', c.kFine N A₁ A₂ t s z z' * (4 * ((shortCutoff N + ‖z.1 - z'.1‖) ^ 2)⁻¹ + 2 * |C|)
          ∂(vlasovMeasure c.f t) ≤ Q * Real.log N ^ 2 * (shortCutoff N + s)⁻¹ := by
  intro χ hχ ω hω T hT c' hc' C Ψ A₁ A₂ hA₁ hA₂
  obtain ⟨C₁₈, hC₁₈, N₁, h18⟩ := two_time_integral_le_nat χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cs, hCs, hsingle⟩ := single_time_integral_le (C := C) hc'
  refine ⟨4 * A₁ * C₁₈ + 4 * |C| * A₁ * Cs + 4 * A₂ * C₁₈ + 4 * |C| * A₂ * Cs, by positivity,
    max N₁ 3, ?_⟩
  intro N hN c hc t ht s hs z
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hε := shortCutoff_pos hN1
  have hε1 := shortCutoff_le_one hN1
  have hτ1 := tauScale_le_one hN1
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2.trans hτ1
  have hω' := hc.2.1
  have adm := hc.2.2
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (adm.bounds t htm)
  have hI2 := h18 N ((le_max_left _ _).trans hN) c hc t ht s hs 2 (Or.inl rfl) z
  have hI3 := h18 N ((le_max_left _ _).trans hN) c hc t ht s hs 3 (Or.inr rfl) z
  have hJ2 := hsingle c T Ψ ω hω hω' adm t ht s ⟨hs0, hs1⟩ N hN3 2 (by norm_num) z
  have hJ3 := hsingle c T Ψ ω hω hω' adm t ht s ⟨hs0, hs1⟩ N hN3 3 (by norm_num) z
  simp only [AvgCtx.relPos_zero adm t z] at hI2 hI3
  norm_num at hI2 hI3
  set ε := shortCutoff N with hεdef
  set μ := vlasovMeasure c.f t with hμ
  set L := Real.log N with hL
  set k0 : Phase → ℝ := fun z' => ((ε + ‖z.1 - z'.1‖) ^ 2)⁻¹ with hk0
  set k2 : Phase → ℝ := fun z' => ((ε + ‖c.relPos t s z z'‖) ^ 2)⁻¹ with hk2
  set k3 : Phase → ℝ := fun z' => ((ε + ‖c.relPos t s z z'‖) ^ 3)⁻¹ with hk3
  have sp0 := AvgCtx.kpow_spec hω hω' adm hε t 0 2 z
  simp only [AvgCtx.relPos_zero adm t z] at sp0
  have sp2 := AvgCtx.kpow_spec hω hω' adm hε t s 2 z
  have sp3 := AvgCtx.kpow_spec hω hω' adm hε t s 3 z
  have int_of : ∀ f : Phase → ℝ, Continuous f → ∀ B : ℝ, (∀ z', 0 ≤ f z' ∧ f z' ≤ B) →
      Integrable f μ := fun f hf B hB =>
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun z' => by
      rw [Real.norm_of_nonneg (hB z').1]; exact (hB z').2)
  have i02 : Integrable (fun z' => k0 z' * k2 z') μ :=
    int_of _ (sp0.1.mul sp2.1) ((ε ^ 2)⁻¹ * (ε ^ 2)⁻¹) fun z' =>
      ⟨mul_nonneg (sp0.2 z').1 (sp2.2 z').1,
        mul_le_mul (sp0.2 z').2 (sp2.2 z').2 (sp2.2 z').1 (by positivity)⟩
  have i03 : Integrable (fun z' => k0 z' * k3 z') μ :=
    int_of _ (sp0.1.mul sp3.1) ((ε ^ 2)⁻¹ * (ε ^ 3)⁻¹) fun z' =>
      ⟨mul_nonneg (sp0.2 z').1 (sp3.2 z').1,
        mul_le_mul (sp0.2 z').2 (sp3.2 z').2 (sp3.2 z').1 (by positivity)⟩
  have i2 : Integrable k2 μ := int_of _ sp2.1 _ sp2.2
  have i3 : Integrable k3 μ := int_of _ sp3.1 _ sp3.2
  have hpt : ∀ z', c.kFine N A₁ A₂ t s z z' * (4 * k0 z' + 2 * |C|) =
      (4 * A₁) * (k0 z' * k2 z') + (2 * |C| * A₁) * k2 z' + (4 * A₂ * s) * (k0 z' * k3 z') +
        (2 * |C| * A₂ * s) * k3 z' := by
    intro z'; simp only [AvgCtx.kFine, hk0, hk2, hk3]; ring
  have hgoal : ∫ z', c.kFine N A₁ A₂ t s z z' * (4 * k0 z' + 2 * |C|) ∂μ =
      (4 * A₁) * ∫ z', k0 z' * k2 z' ∂μ + (2 * |C| * A₁) * ∫ z', k2 z' ∂μ +
        (4 * A₂ * s) * ∫ z', k0 z' * k3 z' ∂μ + (2 * |C| * A₂ * s) * ∫ z', k3 z' ∂μ := by
    simp only [hpt]
    have e1 := integral_add (μ := μ) (((i02.const_mul (4 * A₁)).add
      (i2.const_mul (2 * |C| * A₁))).add (i03.const_mul (4 * A₂ * s)))
      (i3.const_mul (2 * |C| * A₂ * s))
    have e2 := integral_add (μ := μ) ((i02.const_mul (4 * A₁)).add
      (i2.const_mul (2 * |C| * A₁))) (i03.const_mul (4 * A₂ * s))
    have e3 := integral_add (μ := μ) (i02.const_mul (4 * A₁)) (i2.const_mul (2 * |C| * A₁))
    simp only [Pi.add_apply] at e1 e2 e3
    rw [e1, e2, e3, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
  refine ⟨?_, ?_⟩
  · refine ((((i02.const_mul (4 * A₁)).add (i2.const_mul (2 * |C| * A₁))).add
      (i03.const_mul (4 * A₂ * s))).add (i3.const_mul (2 * |C| * A₂ * s))).congr
      (ae_of_all _ fun z' => ?_)
    simp only [Pi.add_apply]
    exact (hpt z').symm
  show ∫ z', c.kFine N A₁ A₂ t s z z' * (4 * k0 z' + 2 * |C|) ∂μ ≤ _
  rw [hgoal]
  have X1 : ∫ z', k0 z' * k2 z' ∂μ ≤ C₁₈ * L ^ 2 * (ε + s)⁻¹ := hI2
  have X3 : ∫ z', k0 z' * k3 z' ∂μ ≤ C₁₈ * L ^ 2 * ((ε + s) ^ 2)⁻¹ := hI3
  have X2 : ∫ z', k2 z' ∂μ ≤ Cs * L := hJ2
  have X4 : ∫ z', k3 z' ∂μ ≤ Cs * L := hJ3
  have hlog1 : 1 ≤ L := by
    have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) hN3')
  have hes : 0 < ε + s := by linarith
  set u := (ε + s)⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2 : ((ε + s) ^ 2)⁻¹ = u * u := by rw [sq, mul_inv]
  have hu1 : 1 ≤ 2 * u := by
    rw [hu, ← div_eq_mul_inv, le_div_iff₀ hes]; linarith
  have hsu : s * u ≤ 1 := by
    rw [hu, ← div_eq_mul_inv, div_le_one hes]; linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hCL : Cs * L ≤ Cs * L ^ 2 * (2 * u) := by
    calc Cs * L ≤ Cs * L ^ 2 := mul_le_mul_of_nonneg_left hLL hCs
      _ ≤ Cs * L ^ 2 * (2 * u) := le_mul_of_one_le_right (by positivity) hu1
  have b1 : 4 * A₁ * ∫ z', k0 z' * k2 z' ∂μ ≤ 4 * A₁ * (C₁₈ * L ^ 2 * u) :=
    mul_le_mul_of_nonneg_left X1 (by positivity)
  have b2 : 2 * |C| * A₁ * ∫ z', k2 z' ∂μ ≤ 2 * |C| * A₁ * (Cs * L ^ 2 * (2 * u)) :=
    mul_le_mul_of_nonneg_left (X2.trans hCL) (by positivity)
  have b3 : 4 * A₂ * s * ∫ z', k0 z' * k3 z' ∂μ ≤ 4 * A₂ * (C₁₈ * L ^ 2 * u) := by
    calc 4 * A₂ * s * ∫ z', k0 z' * k3 z' ∂μ ≤ 4 * A₂ * s * (C₁₈ * L ^ 2 * (u * u)) := by
          rw [← hu2]; exact mul_le_mul_of_nonneg_left X3 (by positivity)
      _ = 4 * A₂ * (C₁₈ * L ^ 2 * u) * (s * u) := by ring
      _ ≤ 4 * A₂ * (C₁₈ * L ^ 2 * u) * 1 :=
          mul_le_mul_of_nonneg_left hsu (by positivity)
      _ = _ := by ring
  have b4 : 2 * |C| * A₂ * s * ∫ z', k3 z' ∂μ ≤ 2 * |C| * A₂ * (Cs * L ^ 2 * (2 * u)) := by
    calc 2 * |C| * A₂ * s * ∫ z', k3 z' ∂μ ≤ 2 * |C| * A₂ * s * (Cs * L ^ 2 * (2 * u)) :=
          mul_le_mul_of_nonneg_left (X4.trans hCL) (by positivity)
      _ ≤ 2 * |C| * A₂ * 1 * (Cs * L ^ 2 * (2 * u)) := by
          gcongr
      _ = _ := by ring
  have : (4 * A₁ * C₁₈ + 4 * |C| * A₁ * Cs + 4 * A₂ * C₁₈ + 4 * |C| * A₂ * Cs) * L ^ 2 * u =
      4 * A₁ * (C₁₈ * L ^ 2 * u) + 2 * |C| * A₁ * (Cs * L ^ 2 * (2 * u)) +
        4 * A₂ * (C₁₈ * L ^ 2 * u) + 2 * |C| * A₂ * (Cs * L ^ 2 * (2 * u)) := by ring
  rw [this]
  linarith

/-- `(z', s) ↦ kFine(s; z, z')` is jointly continuous (`continuous_pathAt_joint`). -/
theorem AvgCtx.continuous_kFine_joint {c : AvgCtx} {T c' C Ψ ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) {N : ℕ}
    (hN : 1 ≤ N) (A₁ A₂ t : ℝ) (z : Phase) :
    Continuous (fun p : Phase × ℝ => c.kFine N A₁ A₂ t p.2 z p.1) := by
  have hε := shortCutoff_pos hN
  have hj := AvgCtx.continuous_pathAt_joint hω hcω adm t
  have hz : Continuous fun p : Phase × ℝ => c.pathAt t p.2 z :=
    hj.comp (continuous_snd.prodMk continuous_const)
  have hz' : Continuous fun p : Phase × ℝ => c.pathAt t p.2 p.1 :=
    hj.comp (continuous_snd.prodMk continuous_fst)
  have hR : Continuous fun p : Phase × ℝ => ‖c.relPos t p.2 z p.1‖ :=
    ((continuous_fst.comp hz).sub (continuous_fst.comp hz')).norm
  have h1 : Continuous fun p : Phase × ℝ => shortCutoff N + ‖c.relPos t p.2 z p.1‖ :=
    continuous_const.add hR
  have hpos : ∀ p : Phase × ℝ, shortCutoff N + ‖c.relPos t p.2 z p.1‖ ≠ 0 := fun p =>
    ne_of_gt (by positivity)
  have h2 := Continuous.inv₀ (h1.pow 2) fun p => pow_ne_zero 2 (hpos p)
  have h3 := Continuous.inv₀ (h1.pow 3) fun p => pow_ne_zero 3 (hpos p)
  unfold AvgCtx.kFine
  exact (continuous_const.mul h2).add ((continuous_const.mul continuous_snd).mul h3)

/-- `ε⁻¹ ≤ N` (`ε = N^{-51/100}`). -/
theorem shortCutoff_inv_le {N : ℕ} (hN : 1 ≤ N) : (shortCutoff N)⁻¹ ≤ N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold shortCutoff
  rw [Real.rpow_neg (by positivity), inv_inv]
  calc (N : ℝ) ^ (51 / 100 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = N := Real.rpow_one _

/-- `∫_0^τ (ε + s)⁻¹ ds = log((ε + τ)/ε) ≤ 2 log N` (`N ≥ 2`). -/
theorem integral_inv_shift_le {N : ℕ} (hN : 2 ≤ N) :
    ∫ s in (0 : ℝ)..tauScale N, (shortCutoff N + s)⁻¹ ≤ 2 * Real.log N := by
  have hN1 : 1 ≤ N := by omega
  have hε := shortCutoff_pos hN1
  have hτ := tauScale_pos hN1
  have hτ1 := tauScale_le_one hN1
  have hε1 := shortCutoff_le_one hN1
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [intervalIntegral.integral_comp_add_left (fun x => x⁻¹) (shortCutoff N), add_zero,
    integral_inv_of_pos hε (by linarith)]
  have hεN := shortCutoff_inv_le hN1
  have h1 : (shortCutoff N + tauScale N) / shortCutoff N ≤ (N : ℝ) ^ 2 := by
    rw [div_le_iff₀ hε]
    have : (1 : ℝ) ≤ N * shortCutoff N := by
      rw [inv_le_iff_one_le_mul₀ hε] at hεN; linarith
    nlinarith
  calc Real.log ((shortCutoff N + tauScale N) / shortCutoff N) ≤ Real.log ((N : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) h1
    _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num

/-- **Time-integrated bound**: `∫ (∫_0^τ F(s) ds) w dμ_t ≤ 2 Q (log N)³` (Tonelli in `(z', s)`,
`kFine_weight_integral_le` for each `s`, `integral_inv_shift_le`). -/
theorem kFine_weight_lintegral_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ A₁ A₂ : ℝ, 0 ≤ A₁ → 0 ≤ A₂ →
    ∃ Q : ℝ, 0 ≤ Q ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      ∫⁻ z', ENNReal.ofReal ((∫ s in (0 : ℝ)..tauScale N, c.kFine N A₁ A₂ t s z z') *
          (4 * ((shortCutoff N + ‖z.1 - z'.1‖) ^ 2)⁻¹ + 2 * |C|)) ∂(vlasovMeasure c.f t) ≤
        ENNReal.ofReal (2 * Q * Real.log N ^ 3) := by
  intro χ hχ ω hω T hT c' hc' C Ψ A₁ A₂ hA₁ hA₂
  obtain ⟨Q, hQ, N₁, hA⟩ := kFine_weight_integral_le χ hχ ω hω T hT c' hc' C Ψ A₁ A₂ hA₁ hA₂
  refine ⟨Q, hQ, max N₁ 3, ?_⟩
  intro N hN c hc t ht z
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hε := shortCutoff_pos hN1
  have hτ := tauScale_pos hN1
  have hω' := hc.2.1
  have adm := hc.2.2
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (adm.bounds t htm)
  have hlog1 : 1 ≤ Real.log N := by
    have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) hN3')
  set ε := shortCutoff N with hεdef
  set τ := tauScale N with hτdef
  set μ := vlasovMeasure c.f t with hμ
  set L := Real.log N with hL
  set w : Phase → ℝ := fun z' => 4 * ((ε + ‖z.1 - z'.1‖) ^ 2)⁻¹ + 2 * |C| with hw
  have hw0 : ∀ z', 0 ≤ w z' := fun z' => by simp only [hw]; positivity
  have hwc : Continuous w := by
    have h1 : Continuous fun z' : Phase => ε + ‖z.1 - z'.1‖ :=
      continuous_const.add (continuous_const.sub continuous_fst).norm
    exact (continuous_const.mul (Continuous.inv₀ (h1.pow 2) fun z' =>
      pow_ne_zero 2 (ne_of_gt (by positivity)))).add continuous_const
  set F : ℝ → Phase → ℝ := fun s z' => c.kFine N A₁ A₂ t s z z' * w z' with hF
  have hF0 : ∀ s, 0 ≤ s → ∀ z', 0 ≤ F s z' := fun s hs z' =>
    mul_nonneg (c.kFine_nonneg hN1 hA₁ hA₂ hs z z') (hw0 z')
  have hFj : Continuous (fun p : Phase × ℝ => F p.2 p.1) :=
    (AvgCtx.continuous_kFine_joint hω hω' adm hN1 A₁ A₂ t z).mul (hwc.comp continuous_fst)
  have hFs : ∀ z', Continuous (fun s => F s z') := fun z' =>
    (AvgCtx.continuous_kFine adm hN1 A₁ A₂ t z z').mul continuous_const
  -- (a), (b): the time integral as a lower integral
  have hab : ∀ z', ENNReal.ofReal ((∫ s in (0 : ℝ)..τ, c.kFine N A₁ A₂ t s z z') * w z') =
      ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (F s z') := by
    intro z'
    rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hτ.le]
    exact ofReal_integral_eq_lintegral_ofReal (hFs z').integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hF0 s hs.1.le z')
  have hmeas : AEMeasurable (Function.uncurry fun z' s => ENNReal.ofReal (F s z'))
      (μ.prod (volume.restrict (Set.Ioc 0 τ))) :=
    (ENNReal.measurable_ofReal.comp hFj.measurable).aemeasurable
  have hper : ∀ s ∈ Set.Ioc 0 τ, ∫⁻ z', ENNReal.ofReal (F s z') ∂μ ≤
      ENNReal.ofReal (Q * L ^ 2 * (ε + s)⁻¹) := by
    intro s hs
    obtain ⟨hi, hb⟩ := hA N ((le_max_left _ _).trans hN) c hc t ht s ⟨hs.1.le, hs.2⟩ z
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z' => hF0 s hs.1.le z')]
    exact ENNReal.ofReal_le_ofReal hb
  have hgc : ContinuousOn (fun s => Q * L ^ 2 * (ε + s)⁻¹) (Set.uIcc 0 τ) := by
    rw [Set.uIcc_of_le hτ.le]
    refine continuousOn_const.mul (ContinuousOn.inv₀ (f := fun s => ε + s) (by fun_prop) ?_)
    intro s hs
    have h0 : (0 : ℝ) ≤ s := hs.1
    exact ne_of_gt (show 0 < ε + s by linarith)
  have hgi : IntegrableOn (fun s => Q * L ^ 2 * (ε + s)⁻¹) (Set.Ioc 0 τ) :=
    hgc.intervalIntegrable.1
  calc ∫⁻ z', ENNReal.ofReal ((∫ s in (0 : ℝ)..τ, c.kFine N A₁ A₂ t s z z') * w z') ∂μ =
        ∫⁻ z', (∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (F s z')) ∂μ := lintegral_congr hab
    _ = ∫⁻ s in Set.Ioc 0 τ, ∫⁻ z', ENNReal.ofReal (F s z') ∂μ := lintegral_lintegral_swap hmeas
    _ ≤ ∫⁻ s in Set.Ioc 0 τ, ENNReal.ofReal (Q * L ^ 2 * (ε + s)⁻¹) :=
        setLIntegral_mono (by fun_prop) hper
    _ = ENNReal.ofReal (∫ s in Set.Ioc 0 τ, Q * L ^ 2 * (ε + s)⁻¹) :=
        (ofReal_integral_eq_lintegral_ofReal hgi (ae_restrict_of_forall_mem measurableSet_Ioc
          fun s hs => by have := hs.1; positivity)).symm
    _ ≤ ENNReal.ofReal (2 * Q * L ^ 3) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← intervalIntegral.integral_of_le hτ.le, intervalIntegral.integral_const_mul]
        have h := integral_inv_shift_le (show 2 ≤ N by omega)
        calc Q * L ^ 2 * ∫ s in (0 : ℝ)..τ, (ε + s)⁻¹ ≤ Q * L ^ 2 * (2 * L) :=
              mul_le_mul_of_nonneg_left h (by positivity)
          _ = 2 * Q * L ^ 3 := by ring

/-- **One pair**: `∫ |g^τ(z, z')| |cPair(z, z')| dμ_t(z') ≤ N⁻² C (log N)⁴` uniformly in `z`
(`gP_fine_bound`, `norm_cPair_le`, `kFine_weight_lintegral_le`, `single_time_integral_le`). -/
theorem pair_lintegral_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C' : ℝ, 0 ≤ C' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z : Phase,
      ∫⁻ z', ENNReal.ofReal (‖c.gP N (tauScale N) t z z'‖ * ‖c.cPair N t z z'‖)
          ∂(vlasovMeasure c.f t) ≤
        ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ * (C' * Real.log N ^ 4)) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  have hlip0 := (lipConst_spec hχ).1
  obtain ⟨N₁, hg⟩ := gP_fine_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Q, hQ, N₂, hA⟩ := kFine_weight_lintegral_le χ hχ ω hω T hT c' hc' C Ψ
    (128 * |Ψ|) (256 * lipConst χ * |Ψ|) (by positivity) (by positivity)
  obtain ⟨Cs, hCs, hsingle⟩ := single_time_integral_le (C := C) hc'
  have hCc : 0 ≤ centreConst c' C Ψ := by
    unfold centreConst; have := (centreLip_spec (C := C) hc').1; positivity
  set Cc := centreConst c' C Ψ with hCcdef
  refine ⟨10 * Q + 8 * Cc * (4 * Cs + 2 * |C|), by positivity, max (max N₁ N₂) 3, ?_⟩
  intro N hN c hc t ht z
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hNN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hε := shortCutoff_pos hN1
  have hτ := tauScale_pos hN1
  have hτ1 := tauScale_le_one hN1
  have hω' := hc.2.1
  have adm := hc.2.2
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hb := adm.bounds t htm
  have hprob := vlasovMeasure_isProbability hb
  have hlog1 : 1 ≤ Real.log N := by
    have hN3' : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    have h3 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact h3.le.trans (Real.log_le_log (by norm_num) hN3')
  have hK := shellCount_add_one_le hN3
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set ε := shortCutoff N with hεdef
  set τ := tauScale N with hτdef
  set μ := vlasovMeasure c.f t with hμ
  set L := Real.log N with hL
  set K := (shellCount N : ℝ) + 1 with hKdef
  set n := (N : ℝ)⁻¹ with hn
  have hn0 : 0 ≤ n := by positivity
  set I : Phase → ℝ := fun z' => ∫ s in (0 : ℝ)..τ,
    c.kFine N (128 * |Ψ|) (256 * lipConst χ * |Ψ|) t s z z' with hI
  set w : Phase → ℝ := fun z' => 4 * ((ε + ‖z.1 - z'.1‖) ^ 2)⁻¹ + 2 * |C| with hw
  have hI0 : ∀ z', 0 ≤ I z' := fun z' =>
    intervalIntegral.integral_nonneg hτ.le fun s hs =>
      c.kFine_nonneg hN1 (by positivity) (by positivity) hs.1 z z'
  have hw0 : ∀ z', 0 ≤ w z' := fun z' => by simp only [hw]; positivity
  have hK0 : 0 ≤ K := by positivity
  have hwc : Continuous w := by
    have h1 : Continuous fun z' : Phase => ε + ‖z.1 - z'.1‖ :=
      continuous_const.add (continuous_const.sub continuous_fst).norm
    exact (continuous_const.mul (Continuous.inv₀ (h1.pow 2) fun z' =>
      pow_ne_zero 2 (ne_of_gt (by positivity)))).add continuous_const
  -- pointwise bound
  have hpt : ∀ z', ENNReal.ofReal (‖c.gP N τ t z z'‖ * ‖c.cPair N t z z'‖) ≤
      ENNReal.ofReal (n ^ 2 * K) * ENNReal.ofReal (I z' * w z') +
        ENNReal.ofReal (n ^ 2 * (8 * Cc * τ ^ 2)) * ENNReal.ofReal (w z') := by
    intro z'
    have h1 := hg N hNN₁ c hc t ht z z'
    have h2 := AvgCtx.norm_cPair_le hω hω' (show 2 ≤ N by omega) hb z z'
    have h3 : ‖c.gP N τ t z z'‖ * ‖c.cPair N t z z'‖ ≤
        (K * (n * I z') + 8 * Cc * τ ^ 2 * n) * (n * w z') :=
      mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by have := hI0 z'; have := hw0 z'; positivity)
        (by have := hw0 z'; positivity)]
    refine ENNReal.ofReal_le_ofReal (h3.trans (le_of_eq ?_))
    ring
  -- the `w` integral
  have hwint : ∫⁻ z', ENNReal.ofReal (w z') ∂μ ≤ ENNReal.ofReal (4 * (Cs * L) + 2 * |C|) := by
    have sp0 := AvgCtx.kpow_spec hω hω' adm hε t 0 2 z
    simp only [AvgCtx.relPos_zero adm t z] at sp0
    have hk0i : Integrable (fun z' => ((ε + ‖z.1 - z'.1‖) ^ 2)⁻¹) μ :=
      Integrable.of_bound sp0.1.aestronglyMeasurable _ (ae_of_all _ fun z' => by
        rw [Real.norm_of_nonneg (sp0.2 z').1]; exact (sp0.2 z').2)
    have hJ := hsingle c T Ψ ω hω hω' adm t ht 0 ⟨le_rfl, zero_le_one⟩ N hN3 2 (by norm_num) z
    simp only [AvgCtx.relPos_zero adm t z] at hJ
    have hwi : Integrable w μ := (hk0i.const_mul 4).add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ hw0)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∫ z', w z' ∂μ = 4 * ∫ z', ((ε + ‖z.1 - z'.1‖) ^ 2)⁻¹ ∂μ + 2 * |C| := by
      simp only [hw]
      rw [integral_add (hk0i.const_mul 4) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
    rw [e]
    linarith
  have hIw := hA N hNN₂ c hc t ht z
  calc ∫⁻ z', ENNReal.ofReal (‖c.gP N τ t z z'‖ * ‖c.cPair N t z z'‖) ∂μ ≤
        ∫⁻ z', (ENNReal.ofReal (n ^ 2 * K) * ENNReal.ofReal (I z' * w z') +
          ENNReal.ofReal (n ^ 2 * (8 * Cc * τ ^ 2)) * ENNReal.ofReal (w z')) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (n ^ 2 * K) * ∫⁻ z', ENNReal.ofReal (I z' * w z') ∂μ +
          ENNReal.ofReal (n ^ 2 * (8 * Cc * τ ^ 2)) * ∫⁻ z', ENNReal.ofReal (w z') ∂μ := by
        have hmw : AEMeasurable (fun z' => ENNReal.ofReal (n ^ 2 * (8 * Cc * τ ^ 2)) *
            ENNReal.ofReal (w z')) μ :=
          ((ENNReal.measurable_ofReal.comp hwc.measurable).const_mul _).aemeasurable
        rw [lintegral_add_right' _ hmw,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (n ^ 2 * K) * ENNReal.ofReal (2 * Q * L ^ 3) +
          ENNReal.ofReal (n ^ 2 * (8 * Cc * τ ^ 2)) * ENNReal.ofReal (4 * (Cs * L) + 2 * |C|) := by
        gcongr
    _ = ENNReal.ofReal (n ^ 2 * K * (2 * Q * L ^ 3) +
          n ^ 2 * (8 * Cc * τ ^ 2) * (4 * (Cs * L) + 2 * |C|)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ * ((10 * Q + 8 * Cc * (4 * Cs + 2 * |C|)) * L ^ 4)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hn, inv_pow]
        have hN2 : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
        have hL3 : 0 ≤ L ^ 3 := by positivity
        have hτ2 : τ ^ 2 ≤ 1 := by nlinarith
        have a1 : K * (2 * Q * L ^ 3) ≤ 10 * Q * L ^ 4 := by
          have := mul_le_mul_of_nonneg_right hK (show 0 ≤ 2 * Q * L ^ 3 by positivity)
          nlinarith
        have a2 : 8 * Cc * τ ^ 2 * (4 * (Cs * L) + 2 * |C|) ≤
            8 * Cc * (4 * Cs + 2 * |C|) * L ^ 4 := by
          have hL4 : L ≤ L ^ 4 := by
            calc L = L * 1 := (mul_one L).symm
              _ ≤ L * L ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hlog1) (by linarith)
              _ = L ^ 4 := by ring
          have hL4' : 1 ≤ L ^ 4 := one_le_pow₀ hlog1
          have b1 : 4 * (Cs * L) + 2 * |C| ≤ (4 * Cs + 2 * |C|) * L ^ 4 := by
            have := mul_le_mul_of_nonneg_left hL4 hCs
            have := mul_le_mul_of_nonneg_left hL4' (abs_nonneg C)
            nlinarith
          calc 8 * Cc * τ ^ 2 * (4 * (Cs * L) + 2 * |C|) ≤
              8 * Cc * 1 * (4 * (Cs * L) + 2 * |C|) := by gcongr
            _ ≤ 8 * Cc * 1 * ((4 * Cs + 2 * |C|) * L ^ 4) := by gcongr
            _ = _ := by ring
        calc ((N : ℝ) ^ 2)⁻¹ * K * (2 * Q * L ^ 3) +
            ((N : ℝ) ^ 2)⁻¹ * (8 * Cc * τ ^ 2) * (4 * (Cs * L) + 2 * |C|) =
            ((N : ℝ) ^ 2)⁻¹ * (K * (2 * Q * L ^ 3) +
              8 * Cc * τ ^ 2 * (4 * (Cs * L) + 2 * |C|)) := by ring
          _ ≤ ((N : ℝ) ^ 2)⁻¹ * (10 * Q * L ^ 4 + 8 * Cc * (4 * Cs + 2 * |C|) * L ^ 4) := by
            gcongr
          _ = _ := by ring

/-- The pair term `(z, z') ↦ |g^τ(z, z')| |cPair(z, z')|` is jointly measurable
(`gP_measurable`, `continuous_cPair`). -/
theorem measurable_pairTerm {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T) {c' : ℝ} (hc' : 0 < c') {C Ψ : ℝ}
    {N : ℕ} (hN : 1 ≤ N) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Measurable (fun p : Phase × Phase =>
      ‖c.gP N (tauScale N) t p.1 p.2‖ * ‖c.cPair N t p.1 p.2‖) := by
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (gP_measurable χ hχ ω hω T hT c' hc' C Ψ N c hc t ht).norm.mul
    (AvgCtx.continuous_cPair hN (hc.2.2.bounds t htm)).measurable.norm

/-- **Sum over ordered pairs**: `∑_{i ≠ j} E |g^τ(z_i, z_j)| |cPair(z_i, z_j)| ≤ C (log N)⁴`
(`pair_lintegral_le` for each pair through `lintegral_pi_pair`, and `N (N - 1) ≤ N²`). -/
theorem pair_sum_lintegral_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C' : ℝ, 0 ≤ C' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∫⁻ Z, ENNReal.ofReal
          (‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖c.cPair N t (Z i) (Z j)‖)
          ∂(Measure.pi (fun _ : Fin N => vlasovMeasure c.f t)) ≤
        ENNReal.ofReal (C' * Real.log N ^ 4) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C', hC', N₀, hB⟩ := pair_lintegral_le χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨C', hC', max N₀ 1, ?_⟩
  intro N hN c hc t ht
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have htm : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (hc.2.2.bounds t htm)
  set μ := vlasovMeasure c.f t with hμ
  set B : ℝ := ((N : ℝ) ^ 2)⁻¹ * (C' * Real.log N ^ 4) with hBdef
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hB0 : 0 ≤ B := by positivity
  have hΦm : Measurable (Function.uncurry fun x y : Phase => ENNReal.ofReal
      (‖c.gP N (tauScale N) t x y‖ * ‖c.cPair N t x y‖)) :=
    ENNReal.measurable_ofReal.comp (measurable_pairTerm hχ hω hT hc' hN1 hc ht)
  have hpair : ∀ i j : Fin N, i ≠ j →
      ∫⁻ Z, ENNReal.ofReal (‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖c.cPair N t (Z i) (Z j)‖)
        ∂(Measure.pi fun _ : Fin N => μ) ≤ ENNReal.ofReal B := by
    intro i j hij
    rw [lintegral_pi_pair μ hij (fun x y => ENNReal.ofReal
      (‖c.gP N (tauScale N) t x y‖ * ‖c.cPair N t x y‖)) hΦm]
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖c.gP N (tauScale N) t x y‖ * ‖c.cPair N t x y‖) ∂μ ∂μ
        ≤ ∫⁻ _x, ENNReal.ofReal B ∂μ :=
          lintegral_mono fun x => hB N ((le_max_left _ _).trans hN) c hc t ht x
      _ = ENNReal.ofReal B := by rw [lintegral_const, measure_univ, mul_one]
  calc ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∫⁻ Z, ENNReal.ofReal
        (‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖c.cPair N t (Z i) (Z j)‖)
        ∂(Measure.pi fun _ : Fin N => μ) ≤
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ENNReal.ofReal B :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
          hpair i j (Finset.ne_of_mem_erase hj).symm
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, ENNReal.ofReal B :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    _ = ENNReal.ofReal (∑ _i : Fin N, ∑ _j : Fin N, B) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hB0]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hB0]
    _ = ENNReal.ofReal (C' * Real.log N ^ 4) := by
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hBdef]
        have hNpos : (N : ℝ) ≠ 0 := by positivity
        field_simp

/-- `(2 E / u)^n ≤ e^{-n}` when `E ≤ Etot` and `2 Etot ≤ e^{-1} u` (the end of the proof of
`exp_event_le`, for an arbitrary expectation `E`). -/
theorem ratio_pow_le_exp {E : ENNReal} {Etot u : ℝ} (hu : 0 < u) (hE : E ≤ ENNReal.ofReal Etot)
    (hratio : 2 * Etot ≤ Real.exp (-1) * u) (n : ℕ) :
    (2 * E / ENNReal.ofReal u) ^ n ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  have h1 : 2 * E / ENNReal.ofReal u ≤ ENNReal.ofReal (Real.exp (-1)) := by
    have h2 : 2 * E ≤ ENNReal.ofReal (2 * Etot) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      simpa using (by gcongr : 2 * E ≤ 2 * ENNReal.ofReal Etot)
    have h3 : ENNReal.ofReal (2 * Etot) ≤ ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal u := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal hratio
    calc _ ≤ ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal u / ENNReal.ofReal u :=
          ENNReal.div_le_div_right (h2.trans h3) _
      _ = _ := by
          refine ENNReal.mul_div_cancel_right ?_ ?_
          · simpa using hu
          · exact ENNReal.ofReal_ne_top
  calc _ ≤ ENNReal.ofReal (Real.exp (-1)) ^ n := pow_le_pow_left₀ bot_le h1 n
    _ = _ := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
        congr 2
        ring

end CoulombCutoff
