module

public import RieszChaos.Estimates.MicroDefs
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set
open scoped BigOperators Topology

/-- On a phase ball of radius `2 * R`, finitely many symbol jets satisfy one
polynomial bound in `R`, with time uniform over the entire profile interval. -/
theorem mthree_symbol_ball_jets {T : ℝ} {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds T a) (n : ℕ) :
    ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ s ∈ profileTimeInterval T,
      ∀ z : Phase, phaseNorm z ≤ 2 * R → ∀ j ≤ n,
        ‖iteratedFDeriv ℝ j (a s) z‖ ≤ C * R ^ k := by
  choose k B hB h using ha.bound
  let K := ∑ i ∈ Finset.range (n + 1), k i
  let C := ∑ i ∈ Finset.range (n + 1), B i * 3 ^ k i
  refine ⟨K, C, Finset.sum_nonneg (fun i _ => mul_nonneg (hB i) (by positivity)), ?_⟩
  intro R hR s hs z hz j hj
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hbr : japaneseBracket z ≤ 3 * R := by
    have hz' : phaseNormSq z ≤ (2 * R) ^ 2 := by
      unfold phaseNorm at hz
      exact (Real.sqrt_le_iff.mp hz).2
    unfold japaneseBracket
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hj' : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  calc
    ‖iteratedFDeriv ℝ j (a s) z‖ ≤ B j * japaneseBracket z ^ k j := h j s hs z
    _ ≤ B j * (3 * R) ^ k j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hbr _) (hB j)
    _ = (B j * 3 ^ k j) * R ^ k j := by rw [mul_pow, mul_assoc]
    _ ≤ C * R ^ K := by
      have hC : B j * 3 ^ k j ≤ C :=
        Finset.single_le_sum (f := fun i => B i * 3 ^ k i) (fun i _ => mul_nonneg (hB i) (by positivity)) hj'
      have hK : k j ≤ K := Finset.single_le_sum (fun i _ => Nat.zero_le (k i)) hj'
      exact mul_le_mul hC (pow_le_pow_right₀ hR hK) (by positivity)
        ((mul_nonneg (hB j) (by positivity)).trans hC)

/-- Choosing the localization exponent before `N` makes the loss in the
symbol jets arbitrarily small. Use `n = 3` for the midpoint symbol. -/
theorem mthree_symbol_power_jets {T : ℝ} {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds T a) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ profileTimeInterval T, ∀ z : Phase, phaseNorm z ≤ 2 * (N : ℝ) ^ τ →
        ∀ j ≤ n, ‖iteratedFDeriv ℝ j (a s) z‖ ≤ C * (N : ℝ) ^ ε := by
  obtain ⟨k, C, hC, hball⟩ := mthree_symbol_ball_jets ha n
  let τ := ε / ((k : ℝ) + 1)
  have hτ : 0 < τ := div_pos hε (by positivity)
  have hτε : τ * (k : ℝ) ≤ ε := by
    calc
      τ * (k : ℝ) ≤ τ * ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hτ.le
      _ = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨τ, hτ, C, hC, fun N hN s hs z hz j hj => ?_⟩
  have hN' : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  refine (hball _ (Real.one_le_rpow hN' hτ.le) s hs z hz j hj).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hN' hτε

end RieszChaos.ProofsB
