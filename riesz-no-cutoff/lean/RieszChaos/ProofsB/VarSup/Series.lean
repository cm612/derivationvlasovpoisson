module

public import RieszChaos.Infra.Schatten

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

private theorem varSup_ennreal_add_sq_le (a b : ℝ≥0∞) :
    (a+b)^2 ≤ 2*(a^2+b^2) := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast (add_sq_le (a := a) (b := b))

/-- A nonnegative series with geometrically decreasing square moments
has a finite square moment. -/
theorem varSup_series {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (F : ℕ → Y → ℝ≥0∞)
    (hm : ∀ n, Measurable (F n)) (B : ℝ≥0∞) (hB : B < ⊤)
    (hb : ∀ n : ℕ, (∫⁻ y, (F n y)^2 ∂ν) ≤ ((1/4 : ℝ≥0∞)^n)*B) :
    (∫⁻ y, (∑' n : ℕ, F n y)^2 ∂ν) < ⊤ := by
  let S (n k : ℕ) (y : Y) := ∑ i ∈ Finset.range n, F (k+i) y
  have hS (n k : ℕ) : Measurable (S n k) :=
    Finset.measurable_sum _ (fun i _ => hm (k+i))
  have hstep (n k : ℕ) (y : Y) : S (n+1) k y = F k y + S n (k+1) y := by
    unfold S
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, ← Nat.add_assoc, Nat.add_right_comm k, add_comm (F k y)]
  have hcancel : (4 : ℝ≥0∞)*(1/4) = 1 := by
    rw [one_div]
    exact ENNReal.mul_inv_cancel (by norm_num) (by simp)
  have hpartial (n k : ℕ) :
      (∫⁻ y, (S n k y)^2 ∂ν) ≤ 4*(((1/4 : ℝ≥0∞)^k)*B) := by
    induction n generalizing k with
    | zero => simp [S]
    | succ n ih =>
      calc
        _ ≤ ∫⁻ y, 2*((F k y)^2+(S n (k+1) y)^2) ∂ν := by
          apply lintegral_mono
          intro y
          dsimp only
          rw [hstep]
          exact varSup_ennreal_add_sq_le _ _
        _ = 2*((∫⁻ y, (F k y)^2 ∂ν)+(∫⁻ y, (S n (k+1) y)^2 ∂ν)) := by
          have hmSum : Measurable (fun y => (F k y)^2+(S n (k+1) y)^2) :=
            ((hm k).pow_const 2).add ((hS n (k+1)).pow_const 2)
          rw [lintegral_const_mul 2 hmSum,
            lintegral_add_left ((hm k).pow_const 2) (fun y => (S n (k+1) y)^2)]
        _ ≤ 2*((1/4 : ℝ≥0∞)^k*B + 4*((1/4 : ℝ≥0∞)^(k+1)*B)) :=
          mul_le_mul_right (add_le_add (hb k) (ih (k+1))) 2
        _ = 2*((1/4 : ℝ≥0∞)^k*B + (4*(1/4 : ℝ≥0∞))*((1/4 : ℝ≥0∞)^k*B)) := by
          rw [pow_succ]
          ring
        _ = _ := by rw [hcancel, one_mul]; ring
  have hmono (y : Y) : Monotone (fun n => S n 0 y) := by
    intro n m hnm
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hnm)
  have he (y : Y) : (∑' n : ℕ, F n y)^2 = ⨆ n, (S n 0 y)^2 := by
    have hsum : (∑' n : ℕ, F n y) = ⨆ n, S n 0 y := by
      simpa only [S, Nat.zero_add] using (ENNReal.tsum_eq_iSup_nat (f := fun n => F n y))
    rw [hsum, sq, ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    apply le_antisymm
    · refine iSup_le fun i => iSup_le fun j => ?_
      calc
        _ ≤ (S (max i j) 0 y)^2 := by
          rw [sq]
          exact mul_le_mul' (hmono y (le_max_left i j)) (hmono y (le_max_right i j))
        _ ≤ _ := le_iSup (fun n => (S n 0 y)^2) (max i j)
    · refine iSup_le fun i => ?_
      rw [sq]
      exact (le_iSup (fun j => S i 0 y * S j 0 y) i).trans
        (le_iSup (fun k => ⨆ j, S k 0 y * S j 0 y) i)
  simp_rw [he]
  rw [lintegral_iSup (fun n => (hS n 0).pow_const 2)
    (fun n m hnm y => pow_le_pow_left (hmono y hnm) 2)]
  have H : (⨆ n : ℕ, ∫⁻ y, (S n 0 y)^2 ∂ν) ≤ 4*B :=
    iSup_le (fun n => by simpa only [pow_zero, one_mul] using hpartial n 0)
  exact H.trans_lt (ENNReal.mul_lt_top (by simp) hB)

end RieszChaos.ProofsB
