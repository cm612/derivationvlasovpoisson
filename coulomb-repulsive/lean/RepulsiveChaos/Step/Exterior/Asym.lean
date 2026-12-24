module

public import RepulsiveChaos.Step.Exterior.Final

@[expose] public section

namespace RepulsiveChaos

open Filter Topology Asymptotics

lemma ev_rpow_ge (e A : ℝ) (he : 0 < e) : ∀ᶠ N : ℕ in atTop, A ≤ (N : ℝ) ^ e := by
  have h := (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  exact h.eventually_ge_atTop A

lemma ev_rpow_lt (e ε : ℝ) (he : e < 0) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ e < ε := by
  have h := (tendsto_rpow_neg_atTop (y := -e) (by linarith)).comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun N : ℕ => (N : ℝ) ^ e) atTop (𝓝 0) := by
    simp only [Function.comp_def, neg_neg] at h
    exact h
  exact (tendsto_order.1 h').2 ε hε

lemma ev_log_le (e A : ℝ) (he : 0 < e) : ∀ᶠ N : ℕ in atTop, A * Real.log N ≤ (N : ℝ) ^ e := by
  have hA : (0 : ℝ) < 1 / (|A| + 1) := by positivity
  have h := tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop he).bound hA)
  filter_upwards [h, eventually_ge_atTop 1] with N hN hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1'
  have hpos : 0 < (N : ℝ) ^ e := Real.rpow_pos_of_pos (by linarith) e
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog, abs_of_pos hpos] at hN
  have h1 : A * Real.log N ≤ |A| * Real.log N :=
    mul_le_mul_of_nonneg_right (le_abs_self A) hlog
  have h2 : |A| * Real.log N ≤ |A| * (1 / (|A| + 1) * (N : ℝ) ^ e) :=
    mul_le_mul_of_nonneg_left hN (abs_nonneg A)
  have h4 : |A| * (1 / (|A| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have h5 : |A| * (1 / (|A| + 1) * (N : ℝ) ^ e) ≤ (N : ℝ) ^ e := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hpos.le h4
  linarith

lemma spacingD_mul_eq (N : ℕ) (hN : 0 < N) :
    (N : ℝ) * spacingD N = (N : ℝ) ^ ((2 : ℝ) / 3) := by
  unfold spacingD
  rw [show (2 : ℝ) / 3 = 1 + (-1 / 3) by norm_num,
    Real.rpow_add (by exact_mod_cast hN), Real.rpow_one]

lemma coreRadius_eq (δ : ℝ) (N : ℕ) (hN : 0 < N) :
    coreRadius δ N = (N : ℝ) ^ (δ - 1 / 3) * spacingD N := by
  unfold coreRadius spacingD
  rw [← Real.rpow_add (by exact_mod_cast hN)]
  ring_nf

/-- **All parameter conditions for large `N`.** Uniform in `t` and `f`: only `δ`, `c₀` and `T`. -/
lemma asym_params (δ c₀ T : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100) (hc : 0 < c₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N ∧
      coreRadius δ N ≤ c₀ * spacingD N / 4 ∧
      c₀ ≤ likelihoodScale δ N ∧
      2 ≤ likelihoodScale δ N ∧
      Real.log (6 * ((N : ℝ) + 1)) ≤ likelihoodScale δ N ∧
      1 ≤ (N : ℝ) * (c₀ * spacingD N / 4) ∧
      c₀ * spacingD N / 4 < 1 ∧
      3 * Real.log N * spacingD N ≤ 1 ∧
      Real.log N ≤ likelihoodScale δ N ∧
      T ≤ Real.log N := by
  have hκ : (0 : ℝ) < 1 / 6 - δ / 8 := by linarith
  have e1 := ev_rpow_lt (δ - 1 / 3) (c₀ / 4) (by linarith) (by positivity)
  have e2 := ev_rpow_ge (1 / 6 - δ / 8) c₀ hκ
  have e3 := ev_rpow_ge (1 / 6 - δ / 8) 2 hκ
  have e4 := ev_log_le (1 / 6 - δ / 8) 2 hκ
  have e5 := ev_rpow_ge (1 / 6 - δ / 8) (2 * Real.log 12) hκ
  have e6 := ev_rpow_ge (2 / 3) (4 / c₀) (by norm_num)
  have e7 := ev_rpow_lt (-1 / 3) (4 / c₀) (by norm_num) (by positivity)
  have e8 := ev_log_le (1 / 6) 3 (by norm_num)
  have e9 : ∀ᶠ N : ℕ in atTop, Real.exp T ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp T)
  have e10 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
  have hall := e1.and (e2.and (e3.and (e4.and (e5.and (e6.and (e7.and (e8.and (e9.and e10))))))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hall
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hN₀ N hN
  have hN2 : 2 ≤ N := h10
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hD0 : 0 < spacingD N := spacingD_pos (by omega)
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hp : likelihoodScale δ N = (N : ℝ) ^ (1 / 6 - δ / 8) := rfl
  refine ⟨hN2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coreRadius_eq δ N (by omega)]
    have : (N : ℝ) ^ (δ - 1 / 3) * spacingD N ≤ c₀ / 4 * spacingD N :=
      mul_le_mul_of_nonneg_right h1.le hD0.le
    linarith
  · rw [hp]; exact h2
  · rw [hp]; exact h3
  · rw [hp]
    have hle : Real.log (6 * ((N : ℝ) + 1)) ≤ Real.log (12 * N) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hsplit : Real.log (12 * (N : ℝ)) = Real.log 12 + Real.log N := by
      rw [Real.log_mul (by norm_num) hN0.ne']
    linarith
  · have := spacingD_mul_eq N (by omega)
    have h6' : (4 / c₀) ≤ (N : ℝ) * spacingD N := by
      rw [this]; exact h6
    have : 1 ≤ (N : ℝ) * spacingD N * (c₀ / 4) := by
      have hc4 : (4 / c₀) * (c₀ / 4) = 1 := by field_simp
      nlinarith
    nlinarith
  · have : (N : ℝ) * spacingD N = (N : ℝ) ^ ((2 : ℝ) / 3) := spacingD_mul_eq N (by omega)
    have hD : spacingD N < 4 / c₀ := h7
    have : c₀ * spacingD N / 4 < 1 := by
      rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 4)]
      rw [lt_div_iff₀ hc] at hD
      linarith
    exact this
  · have hsplit : (N : ℝ) ^ (1 / 6 : ℝ) * spacingD N = (N : ℝ) ^ (-1 / 6 : ℝ) := by
      unfold spacingD
      rw [← Real.rpow_add hN0]
      norm_num
    have hle : (N : ℝ) ^ (-1 / 6 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    have hm : 3 * Real.log N ≤ (N : ℝ) ^ (1 / 6 : ℝ) := h8
    calc 3 * Real.log N * spacingD N ≤ (N : ℝ) ^ (1 / 6 : ℝ) * spacingD N :=
          mul_le_mul_of_nonneg_right hm hD0.le
      _ = (N : ℝ) ^ (-1 / 6 : ℝ) := hsplit
      _ ≤ 1 := hle
  · rw [hp]; nlinarith
  · have hT := Real.log_le_log (Real.exp_pos T) h9
    rw [Real.log_exp] at hT
    exact hT

lemma ev_p_le_ND (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100) :
    ∀ᶠ N : ℕ in atTop, 2 * likelihoodScale δ N ≤ (N : ℝ) * spacingD N := by
  have hκ : (0 : ℝ) < 2 / 3 - (1 / 6 - δ / 8) := by linarith
  have e := ev_rpow_ge (2 / 3 - (1 / 6 - δ / 8)) 2 hκ
  filter_upwards [e, eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [spacingD_mul_eq N (by omega)]
  have hsplit : (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ (1 / 6 - δ / 8) *
      (N : ℝ) ^ (2 / 3 - (1 / 6 - δ / 8)) := by
    rw [← Real.rpow_add hN0]; ring_nf
  rw [hsplit, likelihoodScale]
  have hp0 : 0 < (N : ℝ) ^ (1 / 6 - δ / 8) := Real.rpow_pos_of_pos hN0 _
  nlinarith

lemma p_pow6_le (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (hN : 1 ≤ N) :
    likelihoodScale δ N ^ 6 ≤ (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  rw [likelihoodScale, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  calc (N : ℝ) ^ ((1 / 6 - δ / 8) * ((6 : ℕ) : ℝ))
      ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
    _ = (N : ℝ) := Real.rpow_one _

lemma spacingD_le_one (N : ℕ) (hN : 1 ≤ N) : spacingD N ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold spacingD
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)

lemma p_mul_spacingD_le_one (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100) (N : ℕ) (hN : 1 ≤ N) :
    likelihoodScale δ N * spacingD N ≤ 1 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  unfold likelihoodScale spacingD
  rw [← Real.rpow_add hN0]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)

end RepulsiveChaos
