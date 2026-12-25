module

public import ChaosF.Final.Proofs.FbtB

/-! # Thermal main bound, part C: polynomial bound on the likelihood and the tail integral (`fbt_` prefix).

* `fbt_lik_poly`: `|Λ_t(Z)| ≤ M N⁵ (1 + S(Z))` for all `Z` (`0` off the good set).
* `fbt_poly_tail`: `N^k e^{-c p_N} ≤ 1` eventually (`p_N = likelihoodScale N`).
* `fbt_tail_integral`: an abstract bound `∫ L ≤ a + κ ((l/2) ∫W² + (l⁻¹/2) μ(A))` for `A = {a < |L|}`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos
open ChaosF ChaosF.BarrierProofs

/-- `N^k e^{-c p_N} ≤ 1` eventually, for every power `k`. -/
theorem fbt_poly_tail (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ k * Real.exp (-c * likelihoodScale N) ≤ 1 := by
  have ha : 0 < 100315 * eta := by unfold eta; norm_num
  have hg := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) / (100315 * eta)) c hc
  have hh : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (100315 * eta)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hev := (hg.comp hh).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  simp only [Function.comp_apply] at h1
  have hpow : ((N : ℝ) ^ (100315 * eta)) ^ ((k : ℝ) / (100315 * eta)) = (N : ℝ) ^ (k : ℕ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg N), mul_div_cancel₀ _ ha.ne']
    exact_mod_cast Real.rpow_natCast (N : ℝ) k
  rw [hpow] at h1
  unfold likelihoodScale
  exact h1.le

/-- The good-set estimate: `N + S + N T C₁N² ≤ (2 + T C₁) N³ (1 + S)`. -/
lemma fbt_X_le {N : ℕ} (hN : 1 ≤ N) {T C₁ : ℝ} (hT : 0 ≤ T) (hC₁ : 0 ≤ C₁) (S : ℝ) (hS : 0 ≤ S) :
    (N : ℝ) + (S + N * (T * (C₁ * (N : ℝ) ^ 2))) ≤ (2 + T * C₁) * (N : ℝ) ^ 3 * (1 + S) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN3' : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hNr
  have hN3 : (N : ℝ) ≤ (N : ℝ) ^ 3 := le_self_pow₀ hNr (by norm_num)
  have hP : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 * (1 + S) := le_mul_of_one_le_right (by positivity) (by linarith)
  have hQ : (1 + S) ≤ (N : ℝ) ^ 3 * (1 + S) := le_mul_of_one_le_left (by linarith) hN3'
  have hTC : 0 ≤ T * C₁ := mul_nonneg hT hC₁
  have e1 : (N : ℝ) * (T * (C₁ * (N : ℝ) ^ 2)) = (T * C₁) * (N : ℝ) ^ 3 := by ring
  have h3 : (T * C₁) * (N : ℝ) ^ 3 ≤ (T * C₁) * ((N : ℝ) ^ 3 * (1 + S)) :=
    mul_le_mul_of_nonneg_left hP hTC
  have e2 : (2 + T * C₁) * (N : ℝ) ^ 3 * (1 + S) = 2 * ((N : ℝ) ^ 3 * (1 + S)) + (T * C₁) * ((N : ℝ) ^ 3 * (1 + S)) := by
    ring
  rw [e1, e2]
  linarith

/-- **Pointwise bound (thermal)**: `|Λ_t(Z)| ≤ M N⁵ (1 + S(Z))` for `t ∈ [0,T]`, all `Z`. -/
theorem fbt_lik_poly {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {K : Pos → Pos}
    (hK : General.FlowKernel K) (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hKb : ∀ x, ‖K x‖ ≤ C₁ * (N : ℝ) ^ 2) {t : ℝ} (ht : t ∈ Icc 0 T) (Z : Config N) :
    |General.likelihood K f t Z| ≤
      (T * ((C + |γ|) * (C₁ + C)) * (2 + T * C₁)) * (N : ℝ) ^ 5 * (1 + fbtS Z) := by
  have hC0 : 0 ≤ C := hf.C_pos.le
  have hab : 0 ≤ |γ| := abs_nonneg γ
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hNr
  have hS := fbtS_nonneg Z
  have hRHS : 0 ≤ (T * ((C + |γ|) * (C₁ + C)) * (2 + T * C₁)) * (N : ℝ) ^ 5 * (1 + fbtS Z) := by
    have : (0 : ℝ) ≤ 2 + T * C₁ := by have := mul_nonneg hT.le hC₁; linarith
    positivity
  by_cases hZ : Z ∈ General.goodInitial K
  · have hb := fbt_lik_bound hf hK hT hN hC₁ hKb hZ ht
    have hX := fbt_X_le hN hT.le hC₁ (∑ i, ‖(Z i).2‖) (Finset.sum_nonneg fun i _ => norm_nonneg _)
    have hQ : (C + |γ|) * (C₁ * (N : ℝ) ^ 2 + C) ≤ (C + |γ|) * (C₁ + C) * (N : ℝ) ^ 2 := by
      have : C₁ * (N : ℝ) ^ 2 + C ≤ (C₁ + C) * (N : ℝ) ^ 2 := by
        nlinarith [mul_nonneg hC₁ (sub_nonneg.2 hN2), mul_nonneg hC0 (sub_nonneg.2 hN2)]
      have key := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ C + |γ| by linarith)
      calc (C + |γ|) * (C₁ * (N : ℝ) ^ 2 + C) ≤ (C + |γ|) * ((C₁ + C) * (N : ℝ) ^ 2) := key
        _ = (C + |γ|) * (C₁ + C) * (N : ℝ) ^ 2 := by ring
    have hSum : (0 : ℝ) ≤ ∑ i, ‖(Z i).2‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hX0 : 0 ≤ (N : ℝ) + (∑ i, ‖(Z i).2‖ + N * (T * (C₁ * (N : ℝ) ^ 2))) := by
      have : (0 : ℝ) ≤ N * (T * (C₁ * (N : ℝ) ^ 2)) := by positivity
      have : (0 : ℝ) ≤ N := by positivity
      linarith
    have hstep : T * ((C + |γ|) * (C₁ * (N : ℝ) ^ 2 + C) *
        ((N : ℝ) + (∑ i, ‖(Z i).2‖ + N * (T * (C₁ * (N : ℝ) ^ 2))))) ≤
        T * ((C + |γ|) * (C₁ + C) * (N : ℝ) ^ 2 * ((2 + T * C₁) * (N : ℝ) ^ 3 * (1 + fbtS Z))) := by
      apply mul_le_mul_of_nonneg_left _ hT.le
      have hXs : (N : ℝ) + (∑ i, ‖(Z i).2‖ + N * (T * (C₁ * (N : ℝ) ^ 2))) ≤
          (2 + T * C₁) * (N : ℝ) ^ 3 * (1 + fbtS Z) := by
        have e : fbtS Z = ∑ i, ‖(Z i).2‖ := rfl
        rw [e]
        exact hX
      exact mul_le_mul hQ hXs hX0 (by positivity)
    have heq : T * ((C + |γ|) * (C₁ + C) * (N : ℝ) ^ 2 * ((2 + T * C₁) * (N : ℝ) ^ 3 * (1 + fbtS Z))) =
        (T * ((C + |γ|) * (C₁ + C)) * (2 + T * C₁)) * (N : ℝ) ^ 5 * (1 + fbtS Z) := by
      ring
    rw [heq] at hstep
    exact hb.trans hstep
  · have h0 : General.likelihood K f t Z = 0 := by
      unfold General.likelihood
      rw [if_neg hZ]
    rw [h0, abs_zero]
    exact hRHS

/-- Abstract tail integral: `∫ L ≤ a + κ((l/2)∫W² + (l⁻¹/2) μ(A))`, `A = {a < |L|}`, `|L| ≤ κ W`, `W ≥ 1`. -/
theorem fbt_tail_integral {N : ℕ} (μ : Measure (Config N)) [IsProbabilityMeasure μ] (L W : Config N → ℝ)
    (hL : Measurable L) (hW : Measurable W) (hW1 : ∀ Z, 1 ≤ W Z) (hW2 : Integrable (fun Z => W Z ^ 2) μ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hLb : ∀ Z, |L Z| ≤ κ * W Z) {Q2 a l b : ℝ} (ha : 0 ≤ a) (hQ2 : ∫ Z, W Z ^ 2 ∂μ ≤ Q2)
    (hl : 0 < l) (hb : (μ {Z | a < |L Z|}).toReal ≤ b) :
    Integrable L μ ∧ ∫ Z, L Z ∂μ ≤ a + κ * ((l / 2) * Q2 + (l⁻¹ / 2) * b) := by
  set A := {Z | a < |L Z|} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const (continuous_abs.measurable.comp hL)
  have hWle : ∀ Z, W Z ≤ W Z ^ 2 := fun Z => by nlinarith [hW1 Z]
  have hLint : Integrable L μ := by
    refine Integrable.mono' (hW2.const_mul κ) hL.aestronglyMeasurable (ae_of_all _ fun Z => ?_)
    rw [Real.norm_eq_abs]
    exact (hLb Z).trans (mul_le_mul_of_nonneg_left (hWle Z) hκ)
  refine ⟨hLint, ?_⟩
  set I : Config N → ℝ := A.indicator (fun _ => (1 : ℝ)) with hI
  have hind : Integrable I μ := (integrable_const (1 : ℝ)).indicator hAm
  -- pointwise: L ≤ a + κ W 1_A
  have hpt : ∀ Z, L Z ≤ a + κ * (W Z * I Z) := by
    intro Z
    by_cases hz : Z ∈ A
    · rw [hI, indicator_of_mem hz, mul_one]
      have h2 : a < |L Z| := hz
      linarith [hLb Z, le_abs_self (L Z), mul_nonneg hκ (show (0 : ℝ) ≤ W Z by linarith [hW1 Z])]
    · rw [hI, indicator_of_notMem hz, mul_zero, mul_zero, add_zero]
      have hz' : |L Z| ≤ a := not_lt.1 hz
      linarith [le_abs_self (L Z)]
  -- AM-GM: W 1_A ≤ (l/2) W² + (l⁻¹/2) 1_A
  have hamgm : ∀ Z, W Z * I Z ≤ (l / 2) * W Z ^ 2 + (l⁻¹ / 2) * I Z := by
    intro Z
    have hν : l * l⁻¹ = 1 := mul_inv_cancel₀ hl.ne'
    by_cases hz : Z ∈ A
    · rw [hI, indicator_of_mem hz, mul_one, mul_one]
      have h2 : 0 ≤ l * ((l / 2) * W Z ^ 2 + (l⁻¹ / 2) - W Z) := by
        have e : l * ((l / 2) * W Z ^ 2 + (l⁻¹ / 2) - W Z) = (l * W Z - 1) ^ 2 / 2 := by
          linear_combination (1 / 2 : ℝ) * hν
        rw [e]
        positivity
      have h3 := (mul_nonneg_iff_of_pos_left hl).1 h2
      linarith
    · rw [hI, indicator_of_notMem hz]
      simp only [mul_zero, add_zero]
      positivity
  have hmeasI : Measurable I := measurable_const.indicator hAm
  have hWI : Integrable (fun Z => W Z * I Z) μ := by
    refine Integrable.mono' hW2 (hW.mul hmeasI).aestronglyMeasurable (ae_of_all _ fun Z => ?_)
    rw [Real.norm_eq_abs]
    by_cases hz : Z ∈ A
    · rw [hI, indicator_of_mem hz, mul_one, abs_of_nonneg (by linarith [hW1 Z])]
      exact hWle Z
    · rw [hI, indicator_of_notMem hz, mul_zero, abs_zero]
      positivity
  have hmono : ∫ Z, L Z ∂μ ≤ ∫ Z, (a + κ * (W Z * I Z)) ∂μ :=
    integral_mono hLint ((integrable_const a).add (hWI.const_mul κ)) hpt
  have hsplit : ∫ Z, (a + κ * (W Z * I Z)) ∂μ = a + κ * ∫ Z, W Z * I Z ∂μ := by
    rw [integral_add (integrable_const _) (hWI.const_mul _), integral_const_mul, integral_const, probReal_univ,
      one_smul]
  have hmono2 : ∫ Z, W Z * I Z ∂μ ≤ ∫ Z, ((l / 2) * W Z ^ 2 + (l⁻¹ / 2) * I Z) ∂μ :=
    integral_mono hWI ((hW2.const_mul _).add (hind.const_mul _)) hamgm
  have hsplit2 : ∫ Z, ((l / 2) * W Z ^ 2 + (l⁻¹ / 2) * I Z) ∂μ = (l / 2) * ∫ Z, W Z ^ 2 ∂μ + (l⁻¹ / 2) * ∫ Z, I Z ∂μ := by
    rw [integral_add (hW2.const_mul _) (hind.const_mul _), integral_const_mul, integral_const_mul]
  have hI' : ∫ Z, I Z ∂μ = μ.real A := by
    rw [hI, integral_indicator_const (1 : ℝ) hAm, smul_eq_mul, mul_one]
  have hb' : μ.real A ≤ b := by
    rw [measureReal_def]
    exact hb
  have h4 : ∫ Z, W Z * I Z ∂μ ≤ (l / 2) * Q2 + (l⁻¹ / 2) * b := by
    rw [hsplit2, hI'] at hmono2
    have e1 := mul_le_mul_of_nonneg_left hQ2 (by positivity : (0 : ℝ) ≤ l / 2)
    have e2 := mul_le_mul_of_nonneg_left hb' (by positivity : (0 : ℝ) ≤ l⁻¹ / 2)
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hκ
  rw [hsplit] at hmono
  linarith

end ChaosF.Proofs
