module

public import RepulsiveChaos.Stress.Setting

/-! # Growing impulse: dyadic series and covering lemmas (blueprint `G2(a)`). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter

/-- `√(u^s) = u^(s/2)` for `u > 0`. -/
theorem sqrt_rpow_half {u : ℝ} (hu : 0 < u) (s : ℝ) :
    Real.sqrt (u ^ s) = u ^ (s / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le]
  ring_nf

/-- Amplitude bound from the force law: `√(u F(u)) ≤ √(Cg λ) u^{(2-σ)/2}` and `≤ √(Cg λ) u^{-1/2}`. -/
theorem dimForce_amp_le (p : StressParams) (hσ0 : 0 < p.sigma) (hσ1 : p.sigma < 1)
    (hlam : 0 ≤ p.lam) {u : ℝ} (hu : 0 < u) :
    Real.sqrt (u * dimForce p u) ≤ Real.sqrt (ProfileFamily.Cg * p.lam) * u ^ ((2 - p.sigma) / 2) ∧
    Real.sqrt (u * dimForce p u) ≤ Real.sqrt (ProfileFamily.Cg * p.lam) * u ^ (-(1/2:ℝ)) := by
  have hC : 0 ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
  have hF1 : u * dimForce p u ≤ (ProfileFamily.Cg * p.lam) * u ^ (2 - p.sigma) := by
    have h := dimForce_le_pow hσ0 hσ1 hlam hu
    have hu2 := mul_le_mul_of_nonneg_left h hu.le
    have he : u * (ProfileFamily.Cg * (p.lam * u ^ (1 - p.sigma))) =
        (ProfileFamily.Cg * p.lam) * u ^ (2 - p.sigma) := by
      rw [show (2 - p.sigma) = 1 + (1 - p.sigma) by ring, Real.rpow_add hu, Real.rpow_one]
      ring
    linarith
  have hF2 : u * dimForce p u ≤ (ProfileFamily.Cg * p.lam) * u ^ (-1:ℝ) := by
    have h := dimForce_le_inv_sq hσ0 hσ1 hlam hu
    have hu2 := mul_le_mul_of_nonneg_left h hu.le
    have he : u * (ProfileFamily.Cg * (p.lam * u ^ (-2:ℝ))) =
        (ProfileFamily.Cg * p.lam) * u ^ (-1:ℝ) := by
      rw [show (-1:ℝ) = 1 + (-2) by norm_num, Real.rpow_add hu, Real.rpow_one]
      ring
    linarith
  constructor
  · calc Real.sqrt (u * dimForce p u) ≤ Real.sqrt ((ProfileFamily.Cg * p.lam) * u ^ (2 - p.sigma)) :=
          Real.sqrt_le_sqrt hF1
      _ = Real.sqrt (ProfileFamily.Cg * p.lam) * u ^ ((2 - p.sigma) / 2) := by
          rw [Real.sqrt_mul (mul_nonneg hC hlam), sqrt_rpow_half hu]
  · calc Real.sqrt (u * dimForce p u) ≤ Real.sqrt ((ProfileFamily.Cg * p.lam) * u ^ (-1:ℝ)) :=
          Real.sqrt_le_sqrt hF2
      _ = Real.sqrt (ProfileFamily.Cg * p.lam) * u ^ (-(1/2:ℝ)) := by
          rw [Real.sqrt_mul (mul_nonneg hC hlam), sqrt_rpow_half hu, show (-1:ℝ)/2 = -(1/2) by ring]

/-- Geometric bound. -/
theorem geom_partial_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, x ^ k ≤ 1 / (1 - x) := by
  have h := geom_sum_mul x M
  rw [le_div_iff₀ (by linarith)]
  nlinarith [pow_nonneg hx0 M]

/-- Covering of the small dyadic range by shells `((1/2)^k/2, (1/2)^k]`, `k < M`. -/
theorem cover_small_shells (M : ℕ) : ∀ r : ℝ, (1/2:ℝ)^M < r → r ≤ 1 →
    ∃ k < M, (1/2:ℝ)^k / 2 < r ∧ r ≤ (1/2:ℝ)^k := by
  induction M with
  | zero =>
    intro r h1 h2
    norm_num at h1
    linarith
  | succ M ih =>
    intro r h1 h2
    by_cases hM : (1/2:ℝ)^M < r
    · obtain ⟨k, hk, hk1, hk2⟩ := ih r hM h2
      exact ⟨k, by omega, hk1, hk2⟩
    · push_neg at hM
      refine ⟨M, by omega, ?_, hM⟩
      rw [pow_succ] at h1
      linarith

/-- Covering of the large dyadic range by shells `(2^k, 2^{k+1}]`, `k < M`. -/
theorem cover_large_shells (M : ℕ) : ∀ r : ℝ, 1 < r → r ≤ 2^M →
    ∃ k < M, (2:ℝ)^(k+1) / 2 < r ∧ r ≤ (2:ℝ)^(k+1) := by
  induction M with
  | zero =>
    intro r h1 h2
    norm_num at h2
    linarith
  | succ M ih =>
    intro r h1 h2
    by_cases hM : r ≤ (2:ℝ)^M
    · obtain ⟨k, hk, hk1, hk2⟩ := ih r h1 hM
      exact ⟨k, by omega, hk1, hk2⟩
    · push_neg at hM
      refine ⟨M, by omega, ?_, ?_⟩
      · rw [pow_succ]; linarith
      · rw [pow_succ] at h2 ⊢
        linarith

/-- The dyadic amplitude sums are bounded uniformly in the number of shells. -/
theorem dyadic_amp_sum (sigma : ℝ) (hσ : 0 < sigma) (hσ' : sigma < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : StressParams, p.sigma = sigma → 0 ≤ p.lam → ∀ M : ℕ,
      (∑ k ∈ Finset.range M, Real.sqrt ((1/2:ℝ)^k * dimForce p ((1/2:ℝ)^k))) +
      (∑ k ∈ Finset.range M, Real.sqrt ((2:ℝ)^(k+1) * dimForce p ((2:ℝ)^(k+1)))) ≤
        C * Real.sqrt p.lam := by
  have hq0 : (0:ℝ) < (1/2:ℝ)^((2 - sigma) / 2) := by positivity
  have hq1 : (1/2:ℝ)^((2 - sigma) / 2) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hr0 : (0:ℝ) < (2:ℝ)^(-(1/2:ℝ)) := by positivity
  have hr1 : (2:ℝ)^(-(1/2:ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hK : 0 < Real.sqrt ProfileFamily.Cg := Real.sqrt_pos.2 (lt_of_lt_of_le one_pos ProfileFamily.one_le)
  refine ⟨Real.sqrt ProfileFamily.Cg * (1 / (1 - (1/2:ℝ)^((2 - sigma) / 2)) + (2:ℝ)^(-(1/2:ℝ)) / (1 - (2:ℝ)^(-(1/2:ℝ)))), ?_, ?_⟩
  · have h1 : 0 < 1 / (1 - (1/2:ℝ)^((2 - sigma) / 2)) := by apply div_pos one_pos; linarith
    have h2 : 0 < (2:ℝ)^(-(1/2:ℝ)) / (1 - (2:ℝ)^(-(1/2:ℝ))) := div_pos hr0 (by linarith)
    positivity
  intro p hsig hlam M
  have hsq0 : 0 ≤ Real.sqrt (ProfileFamily.Cg * p.lam) := Real.sqrt_nonneg _
  have hQ : Real.sqrt (ProfileFamily.Cg * p.lam) = Real.sqrt ProfileFamily.Cg * Real.sqrt p.lam :=
    Real.sqrt_mul (zero_le_one.trans ProfileFamily.one_le) _
  have hsmall : ∀ k : ℕ, Real.sqrt ((1/2:ℝ)^k * dimForce p ((1/2:ℝ)^k)) ≤
      Real.sqrt (ProfileFamily.Cg * p.lam) * ((1/2:ℝ)^((2 - sigma) / 2)) ^ k := by
    intro k
    have hpos : (0:ℝ) < (1/2:ℝ)^k := by positivity
    have h := (dimForce_amp_le p (hsig ▸ hσ) (hsig ▸ hσ') hlam hpos).1
    rw [hsig] at h
    have e : ((1/2:ℝ)^k) ^ ((2 - sigma) / 2) = ((1/2:ℝ)^((2 - sigma) / 2)) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [e] at h
    exact h
  have hlarge : ∀ k : ℕ, Real.sqrt ((2:ℝ)^(k+1) * dimForce p ((2:ℝ)^(k+1))) ≤
      Real.sqrt (ProfileFamily.Cg * p.lam) * ((2:ℝ)^(-(1/2:ℝ))) ^ (k+1) := by
    intro k
    have hpos : (0:ℝ) < (2:ℝ)^(k+1) := by positivity
    have h := (dimForce_amp_le p (hsig ▸ hσ) (hsig ▸ hσ') hlam hpos).2
    have e : ((2:ℝ)^(k+1)) ^ (-(1/2:ℝ)) = ((2:ℝ)^(-(1/2:ℝ))) ^ (k+1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    rw [e] at h
    exact h
  have hA : (∑ k ∈ Finset.range M, Real.sqrt ((1/2:ℝ)^k * dimForce p ((1/2:ℝ)^k))) ≤
      Real.sqrt (ProfileFamily.Cg * p.lam) * (1 / (1 - (1/2:ℝ)^((2 - sigma) / 2))) := by
    calc (∑ k ∈ Finset.range M, Real.sqrt ((1/2:ℝ)^k * dimForce p ((1/2:ℝ)^k)))
        ≤ ∑ k ∈ Finset.range M, Real.sqrt (ProfileFamily.Cg * p.lam) * ((1/2:ℝ)^((2 - sigma) / 2)) ^ k :=
          Finset.sum_le_sum fun k _ => hsmall k
      _ = Real.sqrt (ProfileFamily.Cg * p.lam) * ∑ k ∈ Finset.range M, ((1/2:ℝ)^((2 - sigma) / 2)) ^ k := by
          rw [Finset.mul_sum]
      _ ≤ Real.sqrt (ProfileFamily.Cg * p.lam) * (1 / (1 - (1/2:ℝ)^((2 - sigma) / 2))) :=
          mul_le_mul_of_nonneg_left (geom_partial_le hq0.le hq1 M) hsq0
  have hB : (∑ k ∈ Finset.range M, Real.sqrt ((2:ℝ)^(k+1) * dimForce p ((2:ℝ)^(k+1)))) ≤
      Real.sqrt (ProfileFamily.Cg * p.lam) * ((2:ℝ)^(-(1/2:ℝ)) / (1 - (2:ℝ)^(-(1/2:ℝ)))) := by
    calc (∑ k ∈ Finset.range M, Real.sqrt ((2:ℝ)^(k+1) * dimForce p ((2:ℝ)^(k+1))))
        ≤ ∑ k ∈ Finset.range M, Real.sqrt (ProfileFamily.Cg * p.lam) * ((2:ℝ)^(-(1/2:ℝ))) ^ (k+1) :=
          Finset.sum_le_sum fun k _ => hlarge k
      _ = Real.sqrt (ProfileFamily.Cg * p.lam) * ((2:ℝ)^(-(1/2:ℝ))) * ∑ k ∈ Finset.range M, ((2:ℝ)^(-(1/2:ℝ))) ^ k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
      _ ≤ Real.sqrt (ProfileFamily.Cg * p.lam) * ((2:ℝ)^(-(1/2:ℝ))) * (1 / (1 - (2:ℝ)^(-(1/2:ℝ)))) :=
          mul_le_mul_of_nonneg_left (geom_partial_le hr0.le hr1 M) (mul_nonneg hsq0 hr0.le)
      _ = Real.sqrt (ProfileFamily.Cg * p.lam) * ((2:ℝ)^(-(1/2:ℝ)) / (1 - (2:ℝ)^(-(1/2:ℝ)))) := by ring
  rw [hQ] at hA hB
  calc _ ≤ _ := add_le_add hA hB
    _ = _ := by ring

end RepulsiveChaos
