module

public import ChaosF.Section3.Proofs.DpNum
public import ChaosF.Section3.Proofs.DpSetup

/-! # Part F, Section 3: exponent facts for the cell tests of `dp_short` (prefix `dpo_`)

`dpo_pow_small` and `dpo_log_pow`: a power of `N` with a negative exponent, times a constant and (for the second)
a power of `logScale N`, is at most `1` for `N` large. `dpo_facts`: the numerical exponent comparisons used in
`DpShort.lean`, all strict, for `β ∈ BetaRange`. The point of `ℓ` (settled on paper): with `p = 2^lg`, `q = 2^lf`,
`Urel = 2^lU sc eU N`, the cell length `ℓ = min(D'', H_s min(1, q/p))` and the cell speed `2 Urel` give the bound
`C L⁴ (6 + 2p) + C L⁴ N B² (2 Urel)⁴ · 6 D''` for the count, and both parts are `≤ M/200`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

/-- A constant times a negative power of `N` is at most `1` for `N` large. -/
lemma dpo_pow_small (c e : ℝ) (he : e < 0) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ^ e ≤ 1 := by
  have ht : Tendsto (fun x : ℝ => c * x ^ e) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.2 he)).const_mul c
    simpa [neg_neg, mul_zero] using h
  have h2 := (ht.comp tendsto_natCast_atTop_atTop).eventually (Iic_mem_nhds (zero_lt_one : (0:ℝ) < 1))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h2
  exact ⟨N₀, fun N hN => Set.mem_Iic.1 (hN₀ N hN)⟩

/-- A constant times `logScale N ^ k` times a negative power of `N` is at most `1` for `N` large. -/
lemma dpo_log_pow (k : ℕ) (c e : ℝ) (he : e < 0) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c * logScale N ^ k * (N : ℝ) ^ e ≤ 1 := by
  set ε : ℝ := (2 : ℝ) ^ e / (|c| + 1) with hε
  have hT : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hlo : (fun x : ℝ => Real.log x ^ (k : ℝ)) =o[atTop] (fun x : ℝ => x ^ (-e)) :=
    isLittleO_log_rpow_rpow_atTop (k : ℝ) (neg_pos.2 he)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (hlo.bound hεpos)
  refine ⟨⌈x₀⌉₊ + 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hN' : x₀ ≤ (N : ℝ) := (Nat.le_ceil x₀).trans (by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ N))
  have hy : x₀ ≤ 2 * (N : ℝ) := by linarith
  have hbd := hx₀ (2 * (N : ℝ)) hy
  have hy0 : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hy0 _)] at hbd
  have hlogk : Real.log (2 * (N : ℝ)) ^ (k : ℝ) = logScale N ^ k := by
    rw [Real.rpow_natCast]; rfl
  rw [hlogk] at hbd
  have hsplit : (2 * (N : ℝ)) ^ e = (2 : ℝ) ^ e * (N : ℝ) ^ e := Real.mul_rpow (by norm_num) (by positivity)
  have hP : (0 : ℝ) < (N : ℝ) ^ e := by positivity
  have hinv : (2 * (N : ℝ)) ^ (-e) * (2 * (N : ℝ)) ^ e = 1 := by
    rw [← Real.rpow_add hy0]; simp
  set A := logScale N ^ k with hA
  have h1 : |A| * ((2 : ℝ) ^ e * (N : ℝ) ^ e) ≤ ε := by
    rw [← hsplit]
    have := mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg hy0.le e)
    rw [mul_assoc, mul_comm _ ((2 * (N : ℝ)) ^ e), hinv, mul_one] at this
    rw [mul_comm]; exact this
  have h4 : c * A * ((2 : ℝ) ^ e * (N : ℝ) ^ e) ≤ |c| * ε := by
    calc c * A * ((2 : ℝ) ^ e * (N : ℝ) ^ e) ≤ |c * A| * ((2 : ℝ) ^ e * (N : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = |c| * (|A| * ((2 : ℝ) ^ e * (N : ℝ) ^ e)) := by rw [abs_mul, mul_assoc]
      _ ≤ |c| * ε := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
  have h5 : c * A * (N : ℝ) ^ e ≤ |c| / (|c| + 1) := by
    have h6 : (2 : ℝ) ^ e * (c * A * (N : ℝ) ^ e) ≤ (2 : ℝ) ^ e * (|c| / (|c| + 1)) := by
      have e6 : (2 : ℝ) ^ e * (c * A * (N : ℝ) ^ e) = c * A * ((2 : ℝ) ^ e * (N : ℝ) ^ e) := by ring
      have e7 : (2 : ℝ) ^ e * (|c| / (|c| + 1)) = |c| * ε := by rw [hε]; ring
      rw [e6, e7]; exact h4
    exact le_of_mul_le_mul_left h6 hT
  have h8 : |c| / (|c| + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  exact h5.trans h8

/-- `ℓ`-cap exponent: `d₀ H_s ≪ b`, i.e. `ed0 + eH < eb` (the margin is `6.1e-5`). -/
lemma dpo_exp_1 : ed0 + eH - eb < 0 := by
  unfold ed0 eH eb eta; norm_num

/-- `B_E ≪ H_s U_*` (with `E_* eP`): `eb + E_* eP < eH + eU`. -/
lemma dpo_exp_2 : EStar * eP + eb - eH - eU < 0 := by
  unfold EStar eP eb eH eU eta; norm_num

/-- `q³ ≪ H_s/b` with `q = 2^lf ≤ P^{E_*}`. -/
lemma dpo_exp_3 : 3 * (EStar * eP) + eb - eH < 0 := by
  unfold EStar eP eb eH eta; norm_num

/-- `H_s ≪ U_*`. -/
lemma dpo_exp_4 : eH - eU < 0 := by
  unfold eH eU eta; norm_num

/-- The count of the mean term: `β + 2 eb + eH - d₀ < 0` (uses `β ≤ 0.739`). -/
lemma dpo_exp_5 (β : ℝ) (hβ : BetaRange β) : β + 2 * eb + eH - ed0 < 0 := by
  obtain ⟨_, h2⟩ := hβ
  unfold eb eH ed0 eta; norm_num; linarith

/-- The count of the constant term: `β - 1 - d₀ - U_* < 0` (uses `β ≤ 0.739`). -/
lemma dpo_exp_6 (β : ℝ) (hβ : BetaRange β) : β - 1 - ed0 - eU < 0 := by
  obtain ⟨_, h2⟩ := hβ
  unfold ed0 eU eta; norm_num; linarith

lemma dpo_exp_7 : 0 < EStar * eP ∧ EStar * eP < 1 := by
  have h := dp_eP_pos
  unfold EStar eP eta at *; norm_num

lemma dpo_exp_8 : eb < 0 ∧ eU < 0 ∧ eH < 0 ∧ -7 < eb ∧ -7 < eU := by
  unfold eb eU eH eta; norm_num

/-- Uniform in `β ≤ 739/1000`: the mean term exponent. -/
lemma dpo_exp_9 : (739 / 1000 : ℝ) + 2 * eb + eH - ed0 < 0 := by
  unfold eb eH ed0 eta; norm_num

/-- Uniform in `β ≤ 739/1000`: the constant term exponent. -/
lemma dpo_exp_10 : (739 / 1000 : ℝ) - 1 - ed0 - eU < 0 := by
  unfold ed0 eU eta; norm_num

end ChaosF.Proofs

end
