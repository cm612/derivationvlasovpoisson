module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Job MKt, lemma F4: dyadic classes of a near pair

For a near pair `(i,l)` with `pr = p` and `pu = v` (and `p ≤ h v`, since `pu ≥ pr/h`), there are dyadic scales
`r = ε 2^a ∈ [p, 2p]` and `u = ε' 2^b ∈ [v, 2v]` with `r ≤ 2 h u`, `r ≤ 2X`, `u ≤ 2Y`, and the weight bound
`q/(p v) ≤ 4 q/(r u)`. The number of classes is then at most the square of the number of dyadic scales.
-/

@[expose] public section

namespace ChaosF.Proofs

/-- A dyadic scale above a point: `x ≤ ε 2^a ≤ 2x` for some `a ∈ ℕ`. -/
theorem mkt_dyadic_pick (ε x : ℝ) (hε : 0 < ε) (hx : ε ≤ x) :
    ∃ a : ℕ, x ≤ ε * 2 ^ a ∧ ε * 2 ^ a ≤ 2 * x := by
  have h1 : 1 ≤ x / ε := (one_le_div hε).2 hx
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
  refine ⟨n + 1, ?_, ?_⟩
  · have h2 := (div_lt_iff₀ hε).1 hn2
    have e : (2 : ℝ) ^ (n + 1) * ε = ε * (2 ^ n * 2) := by ring
    rw [pow_succ]
    linarith [h2, e]
  · have h2 := (le_div_iff₀ hε).1 hn1
    rw [pow_succ]
    nlinarith

/-- The classes of a near pair: dyadic `r ∈ [p, 2p]` and `u ∈ [v, 2v]` with the consequences used later. -/
theorem mkt_class_pick (ε ε' h q p v X Y : ℝ) (hε : 0 < ε) (hε' : 0 < ε') (hh : 0 < h) (hq : 0 ≤ q)
    (hp : ε ≤ p) (hp0 : 0 < p) (hpX : p ≤ X) (hv : ε' ≤ v) (_hv0 : 0 < v) (hvY : v ≤ Y)
    (hpv : p ≤ h * v) :
    ∃ a b : ℕ, p ≤ ε * 2 ^ a ∧ ε * 2 ^ a ≤ 2 * p ∧ ε * 2 ^ a ≤ 2 * X ∧
      v ≤ ε' * 2 ^ b ∧ ε' * 2 ^ b ≤ 2 * v ∧ ε' * 2 ^ b ≤ 2 * Y ∧
      ε * 2 ^ a ≤ 2 * h * (ε' * 2 ^ b) ∧
      q / (p * v) ≤ 4 * q / ((ε * 2 ^ a) * (ε' * 2 ^ b)) := by
  obtain ⟨a, ha1, ha2⟩ := mkt_dyadic_pick ε p hε hp
  obtain ⟨b, hb1, hb2⟩ := mkt_dyadic_pick ε' v hε' hv
  have hr0 : 0 < ε * 2 ^ a := by positivity
  have hu0 : 0 < ε' * 2 ^ b := by positivity
  have hrp : ε * 2 ^ a ≤ 2 * h * (ε' * 2 ^ b) := by
    have : 2 * p ≤ 2 * (h * v) := by linarith
    nlinarith
  refine ⟨a, b, ha1, ha2, by linarith, hb1, hb2, by linarith, hrp, ?_⟩
  have hpr : ε * 2 ^ a / 2 ≤ p := by linarith
  have hvu : ε' * 2 ^ b / 2 ≤ v := by linarith
  calc q / (p * v) ≤ q / ((ε * 2 ^ a / 2) * (ε' * 2 ^ b / 2)) := by
        apply div_le_div_of_nonneg_left hq (by positivity)
        exact mul_le_mul hpr hvu (by positivity) hp0.le
    _ = 4 * q / ((ε * 2 ^ a) * (ε' * 2 ^ b)) := by
        field_simp
        ring

end ChaosF.Proofs
