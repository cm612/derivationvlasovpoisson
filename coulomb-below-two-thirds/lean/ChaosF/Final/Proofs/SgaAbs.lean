module

public import ChaosF.Final.Proofs.SgaDefs

/-! # Job S-A: two analytic facts for the remainder bound (prefix `sga_`)

* `sga_split`: a probability bound for the integral of `R` over the complement of a good set `G`, where `|R| <= a0` on `G`:
  `|int R| <= a0 + (int R^2)/(2a) + (a/2) P(G^c)` for every `a > 0` (pointwise `|R| <= R^2/(2a) + a/2`).
* `sga_absorb`: `N^2 exp(-c p) <= C p/N` for `N >= 2`, `p = likelihoodScale N` (polynomial against exponential). -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set
open scoped ENNReal ContDiff

/-- Splitting `E R` along a good set `G` (`|R| <= a0` on `G`), with the second moment on the complement. -/
theorem sga_split {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (R : α → ℝ) (G : Set α) (hG : MeasurableSet G) (hR : Integrable R μ) (hR2 : Integrable (fun z => R z ^ 2) μ)
    (a0 a : ℝ) (ha : 0 < a) (ha0 : 0 ≤ a0) (h0 : ∀ z ∈ G, |R z| ≤ a0) :
    |∫ z, R z ∂μ| ≤ a0 + (∫ z, R z ^ 2 ∂μ) / (2 * a) + a / 2 * μ.real Gᶜ := by
  have hsplit : ∫ z, R z ∂μ = (∫ z in G, R z ∂μ) + ∫ z in Gᶜ, R z ∂μ :=
    (integral_add_compl hG hR).symm
  have hr1 : μ.real G ≤ 1 := by
    have := measureReal_mono (μ := μ) (Set.subset_univ G)
    simpa using this
  have hG1 : |∫ z in G, R z ∂μ| ≤ a0 := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (s := G) (C := a0) (measure_lt_top μ G)
      (fun z hz => by rw [Real.norm_eq_abs]; exact h0 z hz)
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_of_le_one_right ha0 hr1)
  have hGc1 : |∫ z in Gᶜ, R z ∂μ| ≤ (∫ z, R z ^ 2 ∂μ) / (2 * a) + a / 2 * μ.real Gᶜ := by
    have hint : IntegrableOn (fun z => R z ^ 2 / (2 * a) + a / 2) Gᶜ μ :=
      ((hR2.div_const _).add (integrable_const _)).integrableOn
    calc |∫ z in Gᶜ, R z ∂μ| ≤ ∫ z in Gᶜ, |R z| ∂μ := by
          have := norm_integral_le_integral_norm (μ := μ.restrict Gᶜ) R
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∫ z in Gᶜ, (R z ^ 2 / (2 * a) + a / 2) ∂μ := by
          apply setIntegral_mono_on hR.abs.integrableOn hint hG.compl
          intro z _
          have hq : |R z| * (2 * a) ≤ R z ^ 2 + a ^ 2 := by
            nlinarith [sq_abs (R z), sq_nonneg (|R z| - a)]
          rw [show R z ^ 2 / (2 * a) + a / 2 = (R z ^ 2 + a ^ 2) / (2 * a) by field_simp]
          rw [le_div_iff₀ (by positivity)]
          exact hq
      _ = (∫ z in Gᶜ, R z ^ 2 ∂μ) / (2 * a) + a / 2 * μ.real Gᶜ := by
          rw [integral_add ((hR2.integrableOn).div_const _) (integrable_const _),
            integral_div, integral_const, smul_eq_mul]
          have hres : (μ.restrict Gᶜ).real univ = μ.real Gᶜ := by
            simp [Measure.real]
          rw [hres]
          ring
      _ ≤ (∫ z, R z ^ 2 ∂μ) / (2 * a) + a / 2 * μ.real Gᶜ := by
          have hle : ∫ z in Gᶜ, R z ^ 2 ∂μ ≤ ∫ z, R z ^ 2 ∂μ :=
            setIntegral_le_integral hR2 (ae_of_all _ fun z => sq_nonneg (R z))
          exact add_le_add (div_le_div_of_nonneg_right hle (by positivity : (0:ℝ) ≤ 2 * a)) le_rfl
  rw [hsplit]
  calc |(∫ z in G, R z ∂μ) + ∫ z in Gᶜ, R z ∂μ|
      ≤ |∫ z in G, R z ∂μ| + |∫ z in Gᶜ, R z ∂μ| := abs_add_le _ _
    _ ≤ a0 + ((∫ z, R z ^ 2 ∂μ) / (2 * a) + a / 2 * μ.real Gᶜ) := add_le_add hG1 hGc1
    _ = a0 + (∫ z, R z ^ 2 ∂μ) / (2 * a) + a / 2 * μ.real Gᶜ := by ring

/-- `N^2 exp(-c p) <= C p/N` for `N >= 2` (`p = N^(100315 eta)`): polynomial growth against `exp(-c p)`. -/
theorem sga_absorb (c : ℝ) (hc : 0 < c) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∀ N : ℕ, 2 ≤ N →
      (N : ℝ) ^ 2 * Real.exp (-c * likelihoodScale N) ≤ Ca * (likelihoodScale N / N) := by
  refine ⟨(Nat.factorial 40 : ℝ) / c ^ 40, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  set p := likelihoodScale N with hp_def
  have hp1 : 1 ≤ p := by
    rw [hp_def]; unfold likelihoodScale; exact Real.one_le_rpow hN1 (by norm_num [eta])
  have hp0 : 0 < p := by linarith
  have hpN : (N : ℝ) ^ 3 ≤ p ^ 41 := by
    have hpow : p ^ 41 = (N : ℝ) ^ (100315 * eta * ((41 : ℕ) : ℝ)) := by
      rw [hp_def, likelihoodScale, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    have h3 : (N : ℝ) ^ (3 : ℝ) ≤ (N : ℝ) ^ (100315 * eta * ((41 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [eta])
    rw [hpow, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at *
    exact h3
  have hcp : 0 < (c * p) ^ 40 := pow_pos (mul_pos hc hp0) 40
  have hexp : (c * p) ^ 40 / (Nat.factorial 40 : ℝ) ≤ Real.exp (c * p) :=
    Real.pow_div_factorial_le_exp (c * p) (mul_nonneg hc.le hp0.le) 40
  have hf40 : (0 : ℝ) < (Nat.factorial 40 : ℝ) := by positivity
  have h1 : (c * p) ^ 40 ≤ (Nat.factorial 40 : ℝ) * Real.exp (c * p) := by
    rw [div_le_iff₀ hf40] at hexp; linarith
  have hone : Real.exp (-c * p) * Real.exp (c * p) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hinv : Real.exp (-c * p) * (c * p) ^ 40 ≤ (Nat.factorial 40 : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-c * p)).le
    calc Real.exp (-c * p) * (c * p) ^ 40
        ≤ Real.exp (-c * p) * ((Nat.factorial 40 : ℝ) * Real.exp (c * p)) := this
      _ = (Nat.factorial 40 : ℝ) * (Real.exp (-c * p) * Real.exp (c * p)) := by ring
      _ = (Nat.factorial 40 : ℝ) := by rw [hone, mul_one]
  have hE' : Real.exp (-c * p) * (c ^ 40 * p ^ 40) ≤ (Nat.factorial 40 : ℝ) := by
    rw [← mul_pow]; exact hinv
  have hX : 0 ≤ Real.exp (-c * p) := (Real.exp_pos _).le
  have hc40 : (0 : ℝ) < c ^ 40 := pow_pos hc 40
  have s1 : (N : ℝ) ^ 3 * (Real.exp (-c * p) * c ^ 40) ≤ p ^ 41 * (Real.exp (-c * p) * c ^ 40) :=
    mul_le_mul_of_nonneg_right hpN (mul_nonneg hX hc40.le)
  have s2 : p * (Real.exp (-c * p) * (c ^ 40 * p ^ 40)) ≤ p * (Nat.factorial 40 : ℝ) :=
    mul_le_mul_of_nonneg_left hE' hp0.le
  have hgoal : (N : ℝ) ^ 2 * Real.exp (-c * p) ≤ (Nat.factorial 40 : ℝ) / c ^ 40 * (p / N) := by
    have e : (Nat.factorial 40 : ℝ) / c ^ 40 * (p / N) = (Nat.factorial 40 : ℝ) * p / (c ^ 40 * N) := by
      field_simp
    rw [e, le_div_iff₀ (mul_pos hc40 hN0)]
    nlinarith [s1, s2]
  exact hgoal

end ChaosF
