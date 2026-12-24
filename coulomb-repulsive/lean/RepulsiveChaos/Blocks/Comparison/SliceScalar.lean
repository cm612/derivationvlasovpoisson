module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open Classical

/-- The signed discrepancy of one pair, with a common cutoff coefficient.
The two flags mark a large component and a pair with both labels active.
This is the scalar case split of LW2-6. -/
theorem lw_pair_slice_scalar (p X M χ : ℝ) (hX : 0 ≤ X) (hM : 0 ≤ M)
    (hpX : |p| ≤ X) (hpM : |p| ≤ M) (hχ0 : 0 ≤ χ) (hχ1 : χ ≤ 1)
    (large both far mixed cross same : Prop)
    (hχ : ¬ far → χ = 1)
    (hclass : large → ¬ both → ¬ far → mixed ∨ cross ∨ same) :
    |(if large then χ*p else 0) - (if both then p else 0)| ≤
      (if far ∧ (large ∨ both) then 2*X else 0) +
      (if mixed ∧ large ∧ ¬ both ∧ ¬ far then M else 0) +
      (if both ∧ ¬ large ∧ ¬ far then |p| else 0) +
      (if cross ∧ large ∧ ¬ both ∧ ¬ far then |p| else 0) +
      (if same ∧ large ∧ ¬ both ∧ ¬ far then |p| else 0) := by
  classical
  have hb : |χ*p| ≤ |p| := by
    rw [abs_mul,abs_of_nonneg hχ0]
    exact mul_le_of_le_one_left (abs_nonneg p) hχ1
  have hdiff : |χ*p-p| ≤ 2*X := by
    calc
      _ ≤ |χ*p|+|p| := abs_sub _ _
      _ ≤ X+X := add_le_add (hb.trans hpX) hpX
      _ = _ := by ring
  by_cases hl : large <;> by_cases hb' : both <;> by_cases hf : far
  · simpa [hl,hb',hf] using hdiff
  · simp [hl,hb',hf,hχ hf]
  · simpa [hl,hb',hf, abs_of_nonneg hX] using (hb.trans hpX).trans (show X ≤ 2*X by linarith)
  · have hcases := hclass hl hb' hf
    rw [hχ hf]
    rcases hcases with hm | hc | hs
    · simp [hl,hb',hf,hm,one_mul]
      have hn1 : 0 ≤ (if cross then |p| else 0) := by split <;> positivity
      have hn2 : 0 ≤ (if same then |p| else 0) := by split <;> positivity
      linarith
    · simp [hl,hb',hf,hc,one_mul]
      have hn1 : 0 ≤ (if mixed then M else 0) := by split <;> positivity
      have hn2 : 0 ≤ (if same then |p| else 0) := by split <;> positivity
      linarith
    · simp [hl,hb',hf,hs,one_mul]
      have hn1 : 0 ≤ (if mixed then M else 0) := by split <;> positivity
      have hn2 : 0 ≤ (if cross then |p| else 0) := by split <;> positivity
      linarith
  · simpa [hl,hb',hf] using hpX.trans (show X ≤ 2*X by linarith)
  · simp [hl,hb',hf]
  · simp [hl,hb',hf]
  · simp [hl,hb',hf]

end RepulsiveChaos.BlockTestSplit
