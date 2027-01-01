module

public import VPFPChaos.Tracking.X2.DCompGrowth
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Fintype.Powerset

/-!
# X2: finite cardinal estimates for the component-size union bound

* `trkX2_pow_div_factorial_le`: `j^j / (j-1)! ≤ j (2e)^{j-1}` from Stirling's lower bound.
* `trkX2_card_subsets_with_root_le`: the number of `j`-element subsets of `Fin N`
  containing a fixed label is at most `N^{j-1}/(j-1)!`.
* The number of parent functions on such a subset is at most `j^j`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `j^j / (j-1)! ≤ j (2e)^{j-1}` for `j ≥ 2`, using `Stirling.le_factorial_stirling`. -/
lemma trkX2_pow_div_factorial_le {j : ℕ} (hj : 2 ≤ j) :
    (j : ℝ) ^ j / ((j - 1).factorial : ℝ)
      ≤ (j : ℝ) * (2 * Real.exp 1) ^ (j - 1) := by
  have hj1 : 1 ≤ j := by omega
  set n : ℕ := j - 1 with hn
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hjeq : (j : ℝ) = (n : ℝ) + 1 := by
    have hjn : j = n + 1 := by omega
    rw [hjn]
    push_cast
    ring
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * n) := by
    rw [Real.one_le_sqrt]
    have hpi : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  have hfac : (n / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
    calc (n / Real.exp 1) ^ n
        = 1 * (n / Real.exp 1) ^ n := by ring
      _ ≤ Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1) ^ n :=
          mul_le_mul_of_nonneg_right hsqrt (by positivity)
      _ ≤ (n.factorial : ℝ) := Stirling.le_factorial_stirling n
  have hratio : ((n.factorial : ℝ))⁻¹ ≤ (Real.exp 1 / n) ^ n := by
    have h1 : (0 : ℝ) < (n / Real.exp 1) ^ n := by positivity
    have hinv := one_div_le_one_div_of_le h1 hfac
    have hrew : (1 : ℝ) / ((n / Real.exp 1) ^ n) = (Real.exp 1 / n) ^ n := by
      rw [one_div, ← inv_pow, inv_div]
    rw [hrew] at hinv
    simpa [one_div] using hinv
  have hratio2 : (j : ℝ) / n ≤ 2 := by
    have hj2 : (2 : ℝ) ≤ j := by exact_mod_cast hj
    have hjn : (n : ℝ) = (j : ℝ) - 1 := by linarith
    rw [hjn]
    have hpos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hpos]
    nlinarith
  have hpow_bound : ((j : ℝ) / n) ^ n ≤ (2 : ℝ) ^ n := by
    exact pow_le_pow_left₀ (div_nonneg (by positivity) hnpos.le) hratio2 n
  have hpow_succ : (j : ℝ) ^ j = (j : ℝ) * (j : ℝ) ^ n := by
    have hjn : j = n + 1 := by omega
    rw [hjn, pow_succ]
    ring
  calc (j : ℝ) ^ j / ((j - 1).factorial : ℝ)
      = (j : ℝ) ^ j * ((n.factorial : ℝ))⁻¹ := by
        rw [show j - 1 = n from rfl, div_eq_mul_inv]
    _ ≤ (j : ℝ) ^ j * (Real.exp 1 / n) ^ n :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (j : ℝ) * ((j : ℝ) / n) ^ n * (Real.exp 1) ^ n := by
        rw [hpow_succ, div_pow, div_pow]
        ring_nf
    _ ≤ (j : ℝ) * (2 : ℝ) ^ n * (Real.exp 1) ^ n := by
        have hmul1 : (j : ℝ) * ((j : ℝ) / n) ^ n ≤ (j : ℝ) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left hpow_bound (by positivity)
        exact mul_le_mul_of_nonneg_right hmul1 (by positivity)
    _ = (j : ℝ) * (2 * Real.exp 1) ^ n := by
        rw [mul_assoc, ← mul_pow]
    _ = (j : ℝ) * (2 * Real.exp 1) ^ (j - 1) := rfl

/-- The number of `j`-element subsets of `Fin N` containing a fixed label is at most
`N^{j-1}/(j-1)!`. -/
lemma trkX2_card_subsets_with_root_le {N j : ℕ} (i : Fin N) :
    (Fintype.card {S : Finset (Fin N) // i ∈ S ∧ S.card = j} : ℝ)
      ≤ (N : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ) := by
  classical
  let α := {S : Finset (Fin N) // i ∈ S ∧ S.card = j}
  let β := {T : Finset (Fin N) // T.card = j - 1}
  let f : α → β := fun S =>
    ⟨S.1.erase i, by rw [Finset.card_erase_of_mem S.2.1, S.2.2]⟩
  have hf : Function.Injective f := by
    intro S S' h
    apply Subtype.ext
    have h1 : S.1.erase i = S'.1.erase i := congrArg Subtype.val h
    have hS : i ∈ S.1 := S.2.1
    have hS' : i ∈ S'.1 := S'.2.1
    calc S.1 = insert i (S.1.erase i) := (Finset.insert_erase hS).symm
      _ = insert i (S'.1.erase i) := by rw [h1]
      _ = S'.1 := Finset.insert_erase hS'
  have hle : Fintype.card α ≤ Fintype.card β :=
    Fintype.card_le_of_injective f hf
  have hβ : Fintype.card β = N.choose (j - 1) := by
    have := Fintype.card_finset_len (α := Fin N) (j - 1)
    simpa [β, Fintype.card_fin] using this
  have hle' : (Fintype.card α : ℝ) ≤ (N.choose (j - 1) : ℝ) := by
    rw [← hβ]
    exact_mod_cast hle
  refine hle'.trans ?_
  have hchoose : (N.choose (j - 1) : ℝ)
      ≤ (N : ℝ) ^ (j - 1) / ((j - 1).factorial : ℝ) := by
    have h := Nat.choose_le_pow_div (α := ℝ) (j - 1) N
    simpa using h
  exact hchoose

/-- Number of functions `Fin j → Fin j` is `j^j`. -/
lemma trkX2_card_parent_functions (j : ℕ) :
    Fintype.card (Fin j → Fin j) = j ^ j := by
  rw [Fintype.card_fun]
  simp

end VPFPChaos.Tracking.X2
