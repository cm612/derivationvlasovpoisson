module
public import RepulsiveChaos.Blocks.Mixed.Kernel

/-! Exchange of sums and integrals, error integrands and scales for the mixed impulse split
(MS22-MS26 of `harness/blueprint/lean/MixedSplit.lean`). -/

@[expose] public section
namespace RepulsiveChaos.MixedSplit
open MeasureTheory Set Filter Topology
open Classical


lemma ms25_tendsto (p : ℝ) (hp : 0 < p) :
    Tendsto (fun N : ℕ => logScale N * (N : ℝ) ^ (-p)) atTop (𝓝 0) := by
  have hq : 0 < p / 2 := by positivity
  have hC : 0 ≤ (2:ℝ) ^ (p/2) / (p/2) := by positivity
  have hup : Tendsto (fun N : ℕ => (2:ℝ) ^ (p/2) / (p/2) * (N : ℝ) ^ (-(p/2))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hq).comp tendsto_natCast_atTop_atTop).const_mul ((2:ℝ) ^ (p/2) / (p/2))
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    have h1 : (1:ℝ) ≤ 2 * N := by linarith
    have : 0 ≤ logScale N := Real.log_nonneg h1
    positivity
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0:ℝ) < N := by linarith
    have e1 : ((2:ℝ) * N) ^ (p/2) = 2 ^ (p/2) * (N:ℝ) ^ (p/2) := Real.mul_rpow (by norm_num) hNpos.le
    have e2 : (N:ℝ) ^ (p/2) * (N:ℝ) ^ (-p) = (N:ℝ) ^ (-(p/2)) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hlog : logScale N ≤ ((2:ℝ) * N) ^ (p/2) / (p/2) := Real.log_le_rpow_div (by positivity) hq
    calc logScale N * (N:ℝ) ^ (-p) ≤ (((2:ℝ) * N) ^ (p/2) / (p/2)) * (N:ℝ) ^ (-p) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = (2:ℝ) ^ (p/2) / (p/2) * ((N:ℝ) ^ (p/2) * (N:ℝ) ^ (-p)) := by rw [e1]; ring
      _ = (2:ℝ) ^ (p/2) / (p/2) * (N:ℝ) ^ (-(p/2)) := by rw [e2]


lemma ms25_nonneg (N : ℕ) (hN : 1 ≤ N) : 0 ≤ logScale N := by
  have : (1:ℝ) ≤ 2 * N := by have : (1:ℝ) ≤ N := by exact_mod_cast hN
                             linarith
  exact Real.log_nonneg this

lemma ms25_H (N : ℕ) (hN : 0 < (N:ℝ)) : blockH N = (N:ℝ) ^ (-1/6:ℝ) := by
  unfold blockH spacingD
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le]; norm_num

lemma ms25_lambda (δ : ℝ) (N : ℕ) (hN : 0 < (N:ℝ)) :
    localLambda δ N = (N:ℝ) ^ (-1/6 - 49/50*δ) := by
  have hpos : 0 ≤ charge N / coreRadius δ N := by unfold charge coreRadius; positivity
  have h1 : (N:ℝ)⁻¹ = (N:ℝ) ^ (-1:ℝ) := (Real.rpow_neg_one _).symm
  have h2 : ((N:ℝ) ^ (-1/12-δ/100)) ^ 2 = (N:ℝ) ^ (2*(-1/12-δ/100)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; congr 1; push_cast; ring
  unfold localLambda scatterS
  rw [Real.sq_sqrt hpos]
  unfold charge coreRadius bumpW
  rw [h1, h2, ← Real.rpow_sub hN, ← Real.rpow_sub hN]
  congr 1; ring

/-- (MS25) The smallness conditions for large `N`: `4 K L (C₀ H) ≤ W/4` and `4 K L ⌈C* N^{1/6-δ/8}⌉₊ λ ≤ 1` eventually (`H/W = N^{-1/12+δ/100}`, `λ = N^{-1/6-0.98δ}`). -/
theorem mixed_small_scales (δ Cstar C₀ K : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      4 * K * logScale N * (C₀ * blockH N) ≤ bumpW δ N / 4 ∧
      4 * K * logScale N * (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) * localLambda δ N ≤ 1 := by
  have hp1pos : 0 < 1/12 - δ/100 := by linarith
  have hp2pos : 0 < 221/200 * δ := by positivity
  have hEA : ∀ᶠ N : ℕ in atTop, (16 * (|K| * |C₀|)) * (logScale N * (N:ℝ) ^ (-(1/12 - δ/100))) < 1 := by
    have h := (ms25_tendsto _ hp1pos).const_mul (16 * (|K| * |C₀|))
    rw [mul_zero] at h; exact h.eventually_lt_const one_pos
  have hEB : ∀ᶠ N : ℕ in atTop, (4 * |K| * (|Cstar| + 1)) * (logScale N * (N:ℝ) ^ (-(221/200 * δ))) < 1 := by
    have h := (ms25_tendsto _ hp2pos).const_mul (4 * |K| * (|Cstar| + 1))
    rw [mul_zero] at h; exact h.eventually_lt_const one_pos
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hEA.and hEB)
  refine ⟨N₀, fun N hN hN2 => ?_⟩
  obtain ⟨hA', hB'⟩ := hN₀ N hN
  have hN2' : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0:ℝ) < N := by linarith
  have hL : 0 ≤ logScale N := ms25_nonneg N (by omega)
  have hWpos : 0 < bumpW δ N := by unfold bumpW; positivity
  have hq : 0 ≤ (N:ℝ) ^ (-(1/12 - δ/100)) := by positivity
  have hsplit : (N:ℝ) ^ (-1/6:ℝ) = bumpW δ N * (N:ℝ) ^ (-(1/12 - δ/100)) := by
    unfold bumpW; rw [← Real.rpow_add hNpos]; congr 1; ring
  constructor
  · rw [ms25_H N hNpos, hsplit]
    have hX0 : 0 ≤ logScale N * (N:ℝ) ^ (-(1/12 - δ/100)) := mul_nonneg hL hq
    have hKC : K * C₀ ≤ |K| * |C₀| := by rw [← abs_mul]; exact le_abs_self _
    have h3 : 16 * (K * C₀) * (logScale N * (N:ℝ) ^ (-(1/12 - δ/100))) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (show 16 * (K * C₀) ≤ 16 * (|K| * |C₀|) by linarith) hX0
      linarith
    have h4 : 4 * K * C₀ * (logScale N * (N:ℝ) ^ (-(1/12 - δ/100))) ≤ 1/4 := by linarith
    calc 4 * K * logScale N * (C₀ * (bumpW δ N * (N:ℝ) ^ (-(1/12 - δ/100))))
        = bumpW δ N * (4 * K * C₀ * (logScale N * (N:ℝ) ^ (-(1/12 - δ/100)))) := by ring
      _ ≤ bumpW δ N * (1/4) := mul_le_mul_of_nonneg_left h4 hWpos.le
      _ = bumpW δ N / 4 := by ring
  · have ha1 : (1:ℝ) ≤ (N:ℝ) ^ (1/6 - δ/8) := Real.one_le_rpow (by linarith) (by linarith)
    have ha0 : 0 ≤ (N:ℝ) ^ (1/6 - δ/8) := by positivity
    have hceil : (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) ≤ (|Cstar| + 1) * (N:ℝ) ^ (1/6 - δ/8) := by
      unfold likelihoodScale
      by_cases hc : Cstar * (N:ℝ) ^ (1/6 - δ/8) ≤ 0
      · rw [Nat.ceil_eq_zero.2 hc]; simp; positivity
      · push Not at hc
        have h1 := Nat.ceil_lt_add_one hc.le
        have h2 : Cstar * (N:ℝ) ^ (1/6 - δ/8) ≤ |Cstar| * (N:ℝ) ^ (1/6 - δ/8) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) ha0
        nlinarith [abs_nonneg Cstar]
    have hal : (N:ℝ) ^ (1/6 - δ/8) * localLambda δ N = (N:ℝ) ^ (-(221/200 * δ)) := by
      rw [ms25_lambda δ N hNpos, ← Real.rpow_add hNpos]; congr 1; ring
    have hlam : 0 ≤ localLambda δ N := by unfold localLambda scatterS; positivity
    have hc0 : (0:ℝ) ≤ (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) := Nat.cast_nonneg _
    have h4L : 0 ≤ 4 * |K| * logScale N := by positivity
    have key : 4 * |K| * logScale N * (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) * localLambda δ N ≤
        (4 * |K| * (|Cstar| + 1)) * (logScale N * (N:ℝ) ^ (-(221/200 * δ))) := by
      calc 4 * |K| * logScale N * (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) * localLambda δ N
          ≤ 4 * |K| * logScale N * ((|Cstar| + 1) * (N:ℝ) ^ (1/6 - δ/8)) * localLambda δ N :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil h4L) hlam
        _ = (4 * |K| * (|Cstar| + 1)) * (logScale N * ((N:ℝ) ^ (1/6 - δ/8) * localLambda δ N)) := by ring
        _ = (4 * |K| * (|Cstar| + 1)) * (logScale N * (N:ℝ) ^ (-(221/200 * δ))) := by rw [hal]
    have hK : 4 * K * logScale N * (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) * localLambda δ N ≤
        4 * |K| * logScale N * (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) * localLambda δ N := by
      have hKa : K ≤ |K| := le_abs_self K
      have hpos : 0 ≤ 4 * logScale N * (⌈Cstar * likelihoodScale δ N⌉₊ : ℝ) * localLambda δ N := by positivity
      nlinarith [mul_nonneg (sub_nonneg.2 hKa) hpos]
    linarith


/-- (MS26) Generic integration step: if `0 ≤ Y`, `Y u ≤ c₁ D u + E u` for a.e. `u ∈ Icc 0 t`, `D` and `E` integrable, then `∫_{Icc 0 t} Y ≤ c₁ ∫ D + ∫ E`. -/
theorem integrate_le_of_ae_le {Y D E : ℝ → ℝ} {t c₁ : ℝ} (hY : ∀ u, 0 ≤ Y u) (hD : IntegrableOn D (Icc 0 t)) (hE : IntegrableOn E (Icc 0 t))
    (h : ∀ᵐ u ∂(volume.restrict (Icc 0 t)), Y u ≤ c₁ * D u + E u) :
    ∫ u in Icc 0 t, Y u ≤ c₁ * (∫ u in Icc 0 t, D u) + ∫ u in Icc 0 t, E u := by
  have h1 : ∫ u in Icc 0 t, Y u ≤ ∫ u in Icc 0 t, (c₁ * D u + E u) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall hY) ((hD.const_mul c₁).add hE) h
  rw [integral_add (hD.const_mul c₁) hE, integral_const_mul] at h1
  exact h1

end RepulsiveChaos.MixedSplit
