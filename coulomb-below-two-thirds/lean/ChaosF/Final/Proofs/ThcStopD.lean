module

public import ChaosF.Final.Proofs.ThcStopC
public import ChaosF.Final.Proofs.FbtD

/-! # Stop removal, part D: the work hypothesis, the likelihood identification and numerical lemmas (`thc_` prefix).

`ThcWork` is the score-sum work bound (the statement of the work node); `thc_lik_identity` identifies the two
likelihoods on the good set; `thc_tail_sum` is the exponential bookkeeping of the union bound. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set
open ChaosF.Proofs ChaosF.BarrierProofs
open scoped ENNReal

/-- The score-sum work bound: for every `B > 0` the stopped score sum exceeds the level `p + C₂ ∫(p + Λ⁺)` with
probability at most `exp(-c₁ p)`. -/
def ThcWork (ζ : ℝ → ℝ) (γ T pad C c : ℝ) : Prop :=
  ∃ C₂ > 0, ∀ B > 0, ∃ c₁ > 0, ∃ N₀ : ℕ, ∀ β, BetaRange β → ∀ f, ThermalData γ T pad C c f → ∀ N, N₀ ≤ N → 2 ≤ N →
    productLaw f 0 N {Z₀ | ∃ t ∈ Icc 0 (General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀),
        likelihoodScale N + C₂ * (∫ u in (0:ℝ)..t,
          (likelihoodScale N + max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))) <
          |∫ u in (0:ℝ)..t, scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)|} ≤
      ENNReal.ofReal (Real.exp (-c₁ * likelihoodScale N))

theorem thc_int_max_comm (Λ : ℝ → ℝ) (p t : ℝ) :
    ∫ u in (0:ℝ)..t, (p + max 0 (Λ u)) = ∫ u in (0:ℝ)..t, (p + max (Λ u) 0) := by
  congr 1
  funext u
  rw [max_comm]

/-- `thc_d N = (N^10)⁻¹`. -/
lemma thc_d_eq (N : ℕ) (hN : 1 ≤ N) : thc_d N = ((N : ℝ) ^ 10)⁻¹ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold thc_d
  rw [← Real.rpow_natCast, Real.rpow_neg hN0.le]
  norm_num

lemma thc_hsp_small {N : ℕ} (hN : 2 ≤ N) : 2 * (N : ℝ) ^ 2 * thc_d N ≤ 1 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h8 : (2 : ℝ) ≤ (N : ℝ) ^ 8 := by
    calc (2 : ℝ) ≤ N := hN2
      _ = (N : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hpos : (0 : ℝ) < (N : ℝ) ^ 10 := by positivity
  rw [thc_d_eq N (by omega), mul_inv_le_iff₀ hpos, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left h8 (sq_nonneg (N : ℝ))]

lemma thc_hbs_small {N : ℕ} (hN : 2 ≤ N) {M : ℝ} (hM : 0 ≤ M) (hNM : 8 * M ≤ N) :
    8 * (N : ℝ) ^ 3 * M * thc_d N ≤ 1 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < (N : ℝ) ^ 10 := by positivity
  have h1 : 8 * (N : ℝ) ^ 3 * M ≤ (N : ℝ) ^ 4 := by
    have := mul_le_mul_of_nonneg_left hNM (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 3)
    nlinarith
  have h2 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [thc_d_eq N (by omega), ← div_eq_mul_inv, div_le_one hpos]
  linarith

/-- The mesh has at most `N^11` points for `N ≥ T + 1`. -/
lemma thc_card_le {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) (hNT : T + 1 ≤ N) :
    ((thc_mesh T N).card : ℝ) ≤ (N : ℝ) ^ 11 := by
  have hcard := thc_mesh_card hT hN
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h10 : (1 : ℝ) ≤ (N : ℝ) ^ 10 := one_le_pow₀ hN0
  have h11 : (N : ℝ) ^ 11 = (N : ℝ) * (N : ℝ) ^ 10 := by ring
  have h : (T + 1) * (N : ℝ) ^ 10 ≤ (N : ℝ) ^ 11 := by
    rw [h11]
    exact mul_le_mul_of_nonneg_right hNT (by positivity)
  nlinarith

/-- The exponential bookkeeping of the union bound. -/
lemma thc_tail_sum (p c₁ : ℝ) (hp : 0 ≤ p) (hc₁ : 0 < c₁) (hpK : 2 * Real.log 6 / min c₁ 2 ≤ p) :
    2 * Real.exp (-(2 * p)) + 3 * Real.exp (-(3 * p)) + Real.exp (-(c₁ * p)) ≤
      Real.exp (-(min c₁ 2 / 2 * p)) := by
  set m := min c₁ 2 with hm
  have hm0 : 0 < m := lt_min hc₁ two_pos
  have hmc : m ≤ c₁ := min_le_left _ _
  have hm2 : m ≤ 2 := min_le_right _ _
  have e1 : Real.exp (-(2 * p)) ≤ Real.exp (-(m * p)) := Real.exp_le_exp.2 (by nlinarith)
  have e2 : Real.exp (-(3 * p)) ≤ Real.exp (-(m * p)) := Real.exp_le_exp.2 (by nlinarith)
  have e3 : Real.exp (-(c₁ * p)) ≤ Real.exp (-(m * p)) := Real.exp_le_exp.2 (by nlinarith)
  have hsum : 2 * Real.exp (-(2 * p)) + 3 * Real.exp (-(3 * p)) + Real.exp (-(c₁ * p)) ≤
      6 * Real.exp (-(m * p)) := by linarith
  have hlog : Real.log 6 ≤ m / 2 * p := by
    have h := (div_le_iff₀ hm0).1 hpK
    nlinarith
  have h6 : (6 : ℝ) ≤ Real.exp (m / 2 * p) := by
    rw [← Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 6)]
    exact hlog
  have hsplit : Real.exp (-(m / 2 * p)) = Real.exp (-(m * p)) * Real.exp (m / 2 * p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos : 0 < Real.exp (-(m * p)) := Real.exp_pos _
  calc 2 * Real.exp (-(2 * p)) + 3 * Real.exp (-(3 * p)) + Real.exp (-(c₁ * p))
      ≤ 6 * Real.exp (-(m * p)) := hsum
    _ ≤ Real.exp (-(m * p)) * Real.exp (m / 2 * p) := by nlinarith
    _ = Real.exp (-(m / 2 * p)) := hsplit.symm

lemma thc_ennreal_le {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) {x : ℝ}
    (hx : 0 ≤ x) (h : (μ S).toReal ≤ x) : μ S ≤ ENNReal.ofReal x :=
  (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ S) hx).2 h

end ChaosF
