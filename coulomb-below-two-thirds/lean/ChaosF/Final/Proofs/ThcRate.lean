module

public import ChaosF.Final.Proofs.ThcM
public import ChaosF.Section2.Proofs.LikRateEqScoreSum
public import ChaosF.Final.Proofs.ThcScore
public import ChaosF.Final.Proofs.ThcBias

/-! # Thermal part, item (1): the rate equals the score sum up to `B0 (1 + meanspeed)`.

`thc_rate`: for `ThermalData`, `|likelihoodRate K f t Z - scoreSumS (score f) f K t Z| <= B0 (1 + thc_meanspeed Z)`
uniformly in `beta`, `N >= 2`, `t` in `[0,T]`, with `B0` depending only on the data constants.

The proof is the bias chain of `lk_rate_bound_gen` (LikRateEqScoreSum) with the score bound `||score|| <= C + |gamma| ||v||`
(from `thermal_score_derivatives`, `j = 0`) in place of `||score|| <= C`.  The sum `sum_i ||v_i||` is `N meanspeed`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos
open ChaosF.Proofs

/-- The score of thermal data grows at most linearly in the velocity. -/
lemma thc_score_bound {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖score f t z‖ ≤ C + |γ| * ‖z.2‖ := by
  have h := hf.thermal_score_derivatives t ht z 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at h
  have h2 : ‖γ • z.2‖ = |γ| * ‖z.2‖ := by rw [norm_smul, Real.norm_eq_abs]
  have h3 := norm_sub_le (score f t z) (γ • z.2)
  have h4 := norm_sub_norm_le (score f t z) (γ • z.2)
  have h5 : ‖score f t z‖ ≤ ‖score f t z - γ • z.2‖ + ‖γ • z.2‖ := by
    have := norm_add_le (score f t z - γ • z.2) (γ • z.2)
    simpa using this
  linarith

/-- The field `E` of thermal data is bounded by `C`. -/
lemma thc_E_bound {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (x : Pos) : ‖E f t x‖ ≤ C := by
  have h := hf.field_derivatives t ht (x, 0) 0 (by norm_num)
  simpa only [norm_iteratedFDeriv_zero] using h

/-- The identity estimate for thermal data and a general odd bounded kernel `K`. -/
lemma thc_rate_bound_gen {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) {K : Pos → Pos} (hKm : Measurable K)
    (hKodd : ∀ x, K (-x) = -K x) {M : ℝ} (hM : ∀ x, ‖K x‖ ≤ M)
    {N : ℕ} (hN : 1 ≤ N) (Z : Config N) {ε B₀ : ℝ} (hB₀ : 0 ≤ B₀) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hNε : (N:ℝ) * ε ^ 2 ≤ 1)
    (hbias : ∀ x, ‖forceMean K f t x - E f t x‖ ≤ B₀ * ε ^ 2) :
    |General.likelihoodRate K f t Z - scoreSum f K t Z| ≤
      (C + |γ| * ((N:ℝ)⁻¹ * ∑ i, ‖(Z i).2‖)) * (C + 2 * B₀) := by
  have hC0 : 0 ≤ C := hf.C_pos.le
  have hq : charge N = (N:ℝ)⁻¹ := rfl
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN0 : (N:ℝ) ≠ 0 := hNpos.ne'
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  set m : ℝ := (N:ℝ)⁻¹ * ∑ i, ‖(Z i).2‖ with hm
  have hm0 : 0 ≤ m := mul_nonneg (inv_nonneg.2 hNpos.le) (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hF : ∑ i, inner ℝ (score f t (Z i))
      (charge N • ∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1))
      = charge N * ∑ i, ∑ j ∈ Finset.Ioi i, pairScore f K t (Z i) (Z j) :=
    pair_force_sum K hKodd (fun i => score f t (Z i)) (fun i => (Z i).1) (charge N)
  have hsf : scoreSum f K t Z = (charge N * ∑ i, ∑ j ∈ Finset.Ioi i, pairScore f K t (Z i) (Z j)) -
      (1 - charge N) * ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1) :=
    thcs_scoreSum hf.toDensData ht K hKm hKodd M hM Z hN
  have hrate : General.likelihoodRate K f t Z =
      ∑ i, inner ℝ (score f t (Z i))
        (charge N • ∑ j ∈ Finset.univ.erase i, K ((Z i).1 - (Z j).1))
      - ∑ i, inner ℝ (score f t (Z i)) (E f t (Z i).1) := by
    unfold General.likelihoodRate CoulombCutoff.particleForce charge
    simp only [inner_sub_right, Finset.sum_sub_distrib]
  have hdiff : General.likelihoodRate K f t Z - scoreSum f K t Z =
      ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1 - E f t (Z i).1)
      - charge N * ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1) := by
    rw [hrate, hsf, hF]
    simp only [inner_sub_right, Finset.sum_sub_distrib]
    ring
  have hGE : ∀ i, ‖forceMean K f t (Z i).1 - E f t (Z i).1‖ ≤ B₀ * ε ^ 2 :=
    fun i => hbias (Z i).1
  have hs : ∀ i, ‖score f t (Z i)‖ ≤ C + |γ| * ‖(Z i).2‖ := fun i => thc_score_bound hf ht (Z i)
  have hG : ∀ i, ‖forceMean K f t (Z i).1‖ ≤ C + B₀ := by
    intro i
    have h3 : ‖forceMean K f t (Z i).1‖
        ≤ ‖forceMean K f t (Z i).1 - E f t (Z i).1‖ + ‖E f t (Z i).1‖ := by
      have := norm_add_le (forceMean K f t (Z i).1 - E f t (Z i).1) (E f t (Z i).1)
      simpa using this
    have h4 : B₀ * ε ^ 2 ≤ B₀ := mul_le_of_le_one_right hB₀ hε2
    linarith [hGE i, thc_E_bound hf ht (Z i).1]
  -- the bias sum: at most `(N C + |gamma| N m) * B0 eps^2 <= (C + |gamma| m) B0`
  have hsumv : ∑ i : Fin N, (C + |γ| * ‖(Z i).2‖) = (N:ℝ) * C + |γ| * ((N:ℝ) * m) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp
  have hA : |∑ i, inner ℝ (score f t (Z i))
      (forceMean K f t (Z i).1 - E f t (Z i).1)| ≤ (C + |γ| * m) * B₀ := by
    have h1 : |∑ i, inner ℝ (score f t (Z i))
        (forceMean K f t (Z i).1 - E f t (Z i).1)|
        ≤ ∑ i : Fin N, (C + |γ| * ‖(Z i).2‖) * (B₀ * ε ^ 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hs i) (hGE i) (norm_nonneg _) (by positivity)))
    have h2 : ∑ i : Fin N, (C + |γ| * ‖(Z i).2‖) * (B₀ * ε ^ 2)
        = ((N:ℝ) * C + |γ| * ((N:ℝ) * m)) * (B₀ * ε ^ 2) := by
      rw [← hsumv, Finset.sum_mul]
    have h3 : ((N:ℝ) * C + |γ| * ((N:ℝ) * m)) * (B₀ * ε ^ 2) ≤ (C + |γ| * m) * B₀ := by
      have hpos : 0 ≤ (C + |γ| * m) * B₀ := mul_nonneg (by positivity) hB₀
      have e : ((N:ℝ) * C + |γ| * ((N:ℝ) * m)) * (B₀ * ε ^ 2)
          = (C + |γ| * m) * B₀ * ((N:ℝ) * ε ^ 2) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hNε hpos
      linarith [mul_one ((C + |γ| * m) * B₀)]
    linarith
  have hb : |∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1)|
      ≤ (C + |γ| * m) * (C + B₀) * (N:ℝ) := by
    have h1 : |∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1)|
        ≤ ∑ i : Fin N, (C + |γ| * ‖(Z i).2‖) * (C + B₀) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hs i) (hG i) (norm_nonneg _) (by positivity)))
    have h2 : ∑ i : Fin N, (C + |γ| * ‖(Z i).2‖) * (C + B₀)
        = ((N:ℝ) * C + |γ| * ((N:ℝ) * m)) * (C + B₀) := by
      rw [← hsumv, Finset.sum_mul]
    have h3 : ((N:ℝ) * C + |γ| * ((N:ℝ) * m)) * (C + B₀) = (C + |γ| * m) * (C + B₀) * (N:ℝ) := by
      ring
    linarith
  have hbc : |charge N * ∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1)|
      ≤ (C + |γ| * m) * (C + B₀) := by
    rw [abs_mul, abs_of_nonneg (by rw [hq]; positivity)]
    calc charge N * |∑ i, inner ℝ (score f t (Z i)) (forceMean K f t (Z i).1)|
        ≤ charge N * ((C + |γ| * m) * (C + B₀) * (N:ℝ)) :=
          mul_le_mul_of_nonneg_left hb (by rw [hq]; positivity)
      _ = (C + |γ| * m) * (C + B₀) := by rw [hq]; field_simp
  rw [hdiff]
  refine (abs_sub _ _).trans ?_
  have hfin : (C + |γ| * m) * B₀ + (C + |γ| * m) * (C + B₀) = (C + |γ| * m) * (C + 2 * B₀) := by ring
  linarith [hA, hbc, hfin]

/-- The bias constant of the cutoff (the constant of `lk_rb_bias`). -/
noncomputable def thc_Kbias (C c : ℝ) : ℝ :=
  (C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * (8 * (volume (Metric.ball (0 : Pos) 1)).toReal + 4 * Real.pi)

lemma thc_Kbias_nonneg {C c : ℝ} (hC : 0 < C) : 0 ≤ thc_Kbias C c := by
  have hI : 0 ≤ ∫ v : Pos, Real.exp (-(c * ‖v‖)) := integral_nonneg fun v => (Real.exp_pos _).le
  have hV : 0 ≤ (volume (Metric.ball (0 : Pos) 1)).toReal := ENNReal.toReal_nonneg
  unfold thc_Kbias
  exact mul_nonneg (mul_nonneg hC.le hI) (by linarith [Real.pi_pos, hV])

/-- **Item (1)**: the thermal rate equals the score sum up to `B0 (1 + meanspeed)`. -/
theorem thc_rate (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (γ T pad C c : ℝ) (hC0 : 0 < C) :
    ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f →
      ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ Z : Config N,
        |General.likelihoodRate (coreForce ζ (coreRadius β N)) f t Z -
            scoreSumS (score f) f (coreForce ζ (coreRadius β N)) t Z| ≤ B₀ * (1 + thc_meanspeed Z) := by
  have hK0 := thc_Kbias_nonneg (c := c) hC0
  refine ⟨(C + |γ|) * (C + 2 * thc_Kbias C c), mul_pos (by linarith [abs_nonneg γ]) (by linarith), ?_⟩
  intro β hβ f hf N hN t ht Z
  have hN1 : 1 ≤ N := by omega
  have hεpos := lk_sc_pos β hN1
  have hε1 := lk_sc_le_one (β := β) (by linarith [hβ.1]) hN1
  have hNε := lk_sc_mul_sq hβ.1 hN1
  have ht' : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hbias : ∀ x, ‖forceMean (coreForce ζ (ChaosF.coreRadius β N)) f t x - E f t x‖ ≤
      thc_Kbias C c * (ChaosF.coreRadius β N) ^ 2 := by
    intro x
    unfold thc_Kbias
    exact thk_bias hζ hf.toDensData ht' hεpos hε1 x
  have hK := thc_rate_bound_gen hf ht' (xt_coreForce_meas hζ hεpos)
    (fun x => coreForce_neg ζ _ x) (fun x => lk_rb_core_bound hζ hεpos x) hN1 Z hK0 hεpos hε1
    hNε hbias
  rw [scoreSumS_score]
  have hm0 : 0 ≤ thc_meanspeed Z :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) (Finset.sum_nonneg fun i _ => norm_nonneg _)
  have hm1 : C + |γ| * thc_meanspeed Z ≤ (C + |γ|) * (1 + thc_meanspeed Z) := by
    nlinarith [abs_nonneg γ]
  have hfin : (C + |γ| * thc_meanspeed Z) * (C + 2 * thc_Kbias C c) ≤
      (C + |γ|) * (C + 2 * thc_Kbias C c) * (1 + thc_meanspeed Z) := by
    have := mul_le_mul_of_nonneg_right hm1 (show 0 ≤ C + 2 * thc_Kbias C c by linarith)
    linarith
  exact hK.trans hfin

end ChaosF
