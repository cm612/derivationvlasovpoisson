module

public import ChaosF.Section6.Proofs.StagedPartition
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace ChaosF.S6

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The class containing a fixed label. -/
def stagedClass (c : ι → ℕ) (i : ι) : Finset ι := Finset.univ.filter fun j => c j = c i

/-- One row of the previous-level price. -/
noncomputable def stagedRow (w : ι → ι → ℝ) (c : ι → ℕ) (i : ι) : ℝ :=
  ∑ j ∈ (stagedClass c i).erase i, w i j

theorem stagedRow_sum (w : ι → ι → ℝ) (c : ι → ℕ) :
    ∑ i, stagedRow w c i = stagedPrice w Finset.univ c := by
  classical
  unfold stagedPrice
  apply Finset.sum_congr rfl
  intro i _
  unfold stagedRow
  have heq : (stagedClass c i).erase i =
      Finset.univ.filter (fun j => i ≠ j ∧ c i = c j) := by
    ext j
    simp [stagedClass, and_comm, eq_comm]
  rw [heq, Finset.sum_filter]

omit [DecidableEq ι] in
theorem staged_sum_fibers (c : ι → ℕ) (D : ℕ) (hc : ∀ i, c i < D) (f : ι → ℝ) :
    (∑ j ∈ Finset.range D, ∑ i ∈ Finset.univ.filter (fun i => c i = j), f i) = ∑ i, f i := by
  classical
  exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_range.mpr (hc i)) f

theorem staged_sqrt_budget (k : ℕ) (r : ℕ → ℝ) (hr : ∀ j, 0 ≤ r j) (v t W : ℝ)
    (hv : 0 ≤ v) (ht : 0 ≤ t) (hW : 0 ≤ W) (h : ∑ j ∈ Finset.range (2 ^ (k+1)), r j ≤ W / (2:ℝ)^k) :
    ∑ j ∈ Finset.range (2 ^ (k+1)), Real.sqrt (2 * (2*v*r j) * t) ≤ 3 * Real.sqrt (t*v*W) := by
  let S := Finset.range (2 ^ (k+1))
  let a (j : ℕ) := Real.sqrt (2 * (2*v*r j) * t)
  have ha (j : ℕ) : 0 ≤ a j := Real.sqrt_nonneg _
  have hsquare (j : ℕ) : a j ^ 2 = (4*v*t) * r j := by
    rw [show a j = Real.sqrt (2 * (2*v*r j) * t) from rfl, Real.sq_sqrt]
    · ring
    · have := hr j; positivity
  have hC := sq_sum_le_card_mul_sum_sq (s := S) (f := a)
  simp only [S, Finset.card_range, Nat.cast_pow, Nat.cast_ofNat, hsquare, ← Finset.mul_sum] at hC
  have hsum : (∑ j ∈ S, a j) ^ 2 ≤ 8 * (t*v*W) := by
    apply hC.trans
    change (2 : ℝ) ^ (k+1) * ((4*v*t) * ∑ j ∈ S, r j) ≤ _
    calc
      _ ≤ (2 : ℝ) ^ (k+1) * ((4*v*t) * (W / 2^k)) := by gcongr
      _ = _ := by rw [pow_succ]; field_simp; ring
  have htarget : (3 * Real.sqrt (t*v*W)) ^ 2 = 9 * (t*v*W) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hsum0 : 0 ≤ ∑ j ∈ S, a j := Finset.sum_nonneg fun j _ => ha j
  have htarget0 : 0 ≤ 3 * Real.sqrt (t*v*W) := by positivity
  change (∑ j ∈ S, a j) ≤ _
  apply le_of_sq_le_sq _ htarget0
  rw [htarget]
  linarith [show 0 ≤ t*v*W by positivity]

theorem staged_pow_sum (M : ℕ) : (∑ j ∈ Finset.range M, (2:ℝ)^(j+1)) + 2 = 2 * 2^M := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [show (2:ℝ)^(M+1) = 2^M * 2 by rw [pow_succ]]

end ChaosF.S6
