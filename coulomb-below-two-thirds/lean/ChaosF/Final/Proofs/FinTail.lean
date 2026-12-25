module

public import ChaosF.Final.Proofs.FinKL
public import ChaosF.Section2.Likelihood

/-! # Part F, main_result: a priori bounds on the likelihood (used by F6)

Polynomial tail absorption, the integral of a bounded function against a probability measure, the score/field bound on the
likelihood rate, and the bound `|Λ_t| ≤ T · rate` on the good set (mean value theorem from `Λ_0 = 0`).
-/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter Topology
open scoped ENNReal

/-- `N^3 e^{-c p_N} ≤ 1` eventually, with `p_N = likelihoodScale N = N^{0.100315}`. -/
theorem fin_poly_tail {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ (3 : ℕ) * Real.exp (-c * likelihoodScale N) ≤ 1 := by
  have ha : 0 < 100315 * eta := by unfold eta; norm_num
  have hg := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((3 : ℝ) / (100315 * eta)) c hc
  have hh : Tendsto (fun N : ℕ => (N : ℝ) ^ (100315 * eta)) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hev := (hg.comp hh).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 := hN₀ N hN
  simp only [Function.comp_apply] at h1
  have hpow : ((N : ℝ) ^ (100315 * eta)) ^ ((3 : ℝ) / (100315 * eta)) = (N : ℝ) ^ (3 : ℕ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg N), mul_div_cancel₀ _ ha.ne']
    exact_mod_cast Real.rpow_natCast (N : ℝ) 3
  rw [hpow] at h1
  unfold likelihoodScale
  exact h1.le

/-- Integral of a function bounded by `M` against a probability measure: the part where `|L| ≤ a` contributes `a`. -/
theorem fin_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (L : α → ℝ) (hL : Measurable L) {a M : ℝ} (ha : 0 ≤ a) (hM : ∀ z, |L z| ≤ M) :
    Integrable L μ ∧ ∫ z, L z ∂μ ≤ a + M * (μ {z | a < |L z|}).toReal := by
  have hAbs : Measurable (fun z => |L z|) := continuous_abs.measurable.comp hL
  have hA : MeasurableSet {z | a < |L z|} := measurableSet_lt measurable_const hAbs
  have hint : Integrable L μ := by
    refine (integrable_const M).mono' hL.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hM z
  refine ⟨hint, ?_⟩
  have hbound : ∀ z, L z ≤ a + {z | a < |L z|}.indicator (fun _ => M) z := by
    intro z
    by_cases hz : a < |L z|
    · rw [indicator_of_mem (show z ∈ {z | a < |L z|} from hz)]
      linarith [le_abs_self (L z), hM z]
    · rw [indicator_of_notMem (show z ∉ {z | a < |L z|} from hz)]
      rw [not_lt] at hz
      linarith [le_abs_self (L z)]
  have hg : Integrable (fun z => a + {z | a < |L z|}.indicator (fun _ => M) z) μ :=
    (integrable_const a).add ((integrable_const M).indicator hA)
  calc ∫ z, L z ∂μ ≤ ∫ z, (a + {z | a < |L z|}.indicator (fun _ => M) z) ∂μ :=
        integral_mono hint hg hbound
    _ = a + M * (μ {z | a < |L z|}).toReal := by
        rw [integral_add (integrable_const a) ((integrable_const M).indicator hA), integral_const,
          integral_indicator_const _ hA]
        simp [measureReal_def, mul_comm]

/-- The score and the field are bounded by `Cd` on the padded window; the force `K` is bounded by `C₁ N^2`. -/
theorem fin_rate_bound {K : Pos → Pos} {f : ℝ → Phase → ℝ} {T pad Cd cd C₁ : ℝ} (hf : ChaosData T pad Cd cd f)
    {N : ℕ} (hN : 1 ≤ N) (hC₁ : 0 ≤ C₁) (hK : ∀ x, ‖K x‖ ≤ C₁ * (N : ℝ) ^ 2) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (Z : Config N) :
    |General.likelihoodRate K f t Z| ≤ (N : ℝ) * (Cd * (C₁ * (N : ℝ) ^ 2 + Cd)) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hsc : ∀ z : Phase, ‖score f t z‖ ≤ Cd := by
    intro z
    have h := hf.field_score_derivatives t ht z 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans h
  have hE : ∀ x : Pos, ‖E f t x‖ ≤ Cd := by
    intro x
    have h := hf.field_score_derivatives t ht (x, 0) 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans h
  have hF : ∀ i : Fin N, ‖CoulombCutoff.particleForce K Z i‖ ≤ C₁ * (N : ℝ) ^ 2 := by
    intro i
    unfold CoulombCutoff.particleForce
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hN0.le)]
    have hs : ‖∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1)‖ ≤ (N : ℝ) * (C₁ * (N : ℝ) ^ 2) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => hK _).trans ?_)
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i)
      simp only [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1)‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (C₁ * (N : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hN0.le)
      _ = C₁ * (N : ℝ) ^ 2 := by field_simp
  have hterm : ∀ i : Fin N, |inner ℝ (score f t (Z i)) (CoulombCutoff.particleForce K Z i - E f t (Z i).1)| ≤
      Cd * (C₁ * (N : ℝ) ^ 2 + Cd) := by
    intro i
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hsc (Z i)) ((norm_sub_le _ _).trans (add_le_add (hF i) (hE (Z i).1))) (norm_nonneg _)
      (le_trans (norm_nonneg _) (hsc (Z i)))
  unfold General.likelihoodRate
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hc := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin N)) _ _ (fun i _ => hterm i)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hc
  exact hc

/-- On the good set, `|Λ_t| ≤ T · sup |rate|` for `t ∈ [0,T]` (mean value theorem, `Λ_0 = 0`). -/
theorem fin_lik_bound {K : Pos → Pos} (hK : General.FlowKernel K) {f : ℝ → Phase → ℝ} {T pad Cd cd C₁ : ℝ}
    (hf : ChaosData T pad Cd cd f) (hT : 0 < T) (hpad : 0 < pad) {N : ℕ} (hN : 1 ≤ N) (hC₁ : 0 ≤ C₁)
    (hKb : ∀ x, ‖K x‖ ≤ C₁ * (N : ℝ) ^ 2) {Z : Config N} (hZ : Z ∈ General.goodInitial K) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    |General.likelihood K f t Z| ≤ T * ((N : ℝ) * (Cd * (C₁ * (N : ℝ) ^ 2 + Cd))) := by
  obtain ⟨h0, hder⟩ := likelihood_derivative hK hf hN
  have hsub : Icc 0 T ⊆ paddedWindow T pad := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => General.likelihood K f u Z) (f' := fun u => General.likelihoodRate K f u (General.flow K u Z))
    (s := Icc 0 T) (C := (N : ℝ) * (Cd * (C₁ * (N : ℝ) ^ 2 + Cd)))
    (fun u hu => (hder Z hZ u hu).hasDerivWithinAt)
    (fun u hu => fin_rate_bound hf hN hC₁ hKb (hsub hu) (General.flow K u Z))
    (convex_Icc 0 T) (left_mem_Icc.2 hT.le) ht
  rw [h0 Z, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1] at hmv
  have hR : 0 ≤ (N : ℝ) * (Cd * (C₁ * (N : ℝ) ^ 2 + Cd)) := by
    have := hf.C_pos
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    positivity
  have := mul_le_mul_of_nonneg_left ht.2 hR
  linarith

/-- The likelihood is measurable in the initial configuration, for each time with a density. -/
theorem fin_lik_meas {K : Pos → Pos} (hK : General.FlowKernel K) {f : ℝ → Phase → ℝ} {t : ℝ} {N : ℕ}
    (h0 : fin_Dens f 0) (ht : fin_Dens f t) (hN : 1 ≤ N) :
    Measurable (General.likelihood (N := N) K f t) := by
  obtain ⟨hm, _, _, hjoint, _, _⟩ := BarrierProofs.bf_flow_general K hK N hN
  have hden := fin_density hK h0 hN
  have hfl : Measurable (fun Z : Config N => General.flow K t Z) :=
    hjoint.comp (measurable_const.prodMk measurable_id)
  have hF : Measurable (fun Z : Config N => General.particleDensity K f t (General.flow K t Z)) :=
    hden.1.comp (measurable_const.prodMk hfl)
  have hR : Measurable (fun Z : Config N => ∏ i, f t (General.flow K t Z i)) :=
    Finset.measurable_prod _ (fun i _ => ht.meas.comp ((measurable_pi_apply i).comp hfl))
  have hmain : Measurable (fun Z : Config N =>
      Real.log (General.particleDensity K f t (General.flow K t Z)) - Real.log (∏ i, f t (General.flow K t Z i))) :=
    (Real.measurable_log.comp hF).sub (Real.measurable_log.comp hR)
  unfold General.likelihood
  exact Measurable.ite hm hmain measurable_const

end ChaosF
