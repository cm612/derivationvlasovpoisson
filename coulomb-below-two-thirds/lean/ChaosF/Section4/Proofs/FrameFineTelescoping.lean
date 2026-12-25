module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- Sum the error of a restart at each interval, without discarding
the short terminal interval. -/
theorem frame_fine_telescope (n : ℕ) (forecast current budget : ℕ→ℝ)
    (h : ∀ j<n,|forecast j-current j-forecast (j+1)|≤ budget j) :
    |∑ j∈range n,current j|≤|forecast 0|+|forecast n|+∑ j∈range n,budget j := by
  have hs : |∑ j∈range n,(forecast j-current j-forecast (j+1))|≤∑ j∈range n,budget j := by
    calc
      _ ≤ ∑ j∈range n,|forecast j-current j-forecast (j+1)| := by
        simpa only [←Real.norm_eq_abs] using norm_sum_le _ _
      _ ≤ _ := sum_le_sum fun j hj=>h j (mem_range.mp hj)
  have hEq : ∑ j∈range n,(forecast j-current j-forecast (j+1))=
      forecast 0-forecast n-∑ j∈range n,current j := by
    calc
      _ = ∑ j∈range n,((forecast j-forecast (j+1))-current j) := sum_congr rfl (fun _ _=>by ring)
      _ = _ := by rw [sum_sub_distrib,sum_range_sub']
  rw [hEq] at hs
  calc
    _ = |(forecast 0-forecast n)-(forecast 0-forecast n-∑ j∈range n,current j)| := by congr 1; ring
    _ ≤ |forecast 0-forecast n|+|forecast 0-forecast n-∑ j∈range n,current j| := by
      have hab := abs_add_le (forecast 0-forecast n) (-(forecast 0-forecast n-∑ j∈range n,current j))
      rw [abs_neg] at hab
      exact hab
    _ ≤ _ := by
      have h := abs_add_le (forecast 0) (-forecast n)
      rw [←sub_eq_add_neg,abs_neg] at h
      linarith

/-- Combine the inner telescopes with the outer restart telescope.
The marker/predictor error on the current outer interval and the
per-inner-step error enter separately. -/
theorem frame_fine_double_telescope (n : ℕ) (m : ℕ→ℕ)
    (forecast current budget currentErr : ℕ→ℝ)
    (innerForecast innerWork innerErr : ℕ→ℕ→ℝ)
    (hOuter : ∀ j<n,|forecast j-current j-forecast (j+1)|≤ budget j)
    (hStart : ∀ j<n,|current j-innerForecast j 0|≤ currentErr j)
    (hEnd : ∀ j<n,innerForecast j (m j)=0)
    (hInner : ∀ j<n,∀ i<m j,|innerForecast j i-innerWork j i-innerForecast j (i+1)|≤ innerErr j i) :
    |∑ j∈range n,∑ i∈range (m j),innerWork j i|≤
      |forecast 0|+|forecast n|+
        ∑ j∈range n,(budget j+currentErr j+∑ i∈range (m j),innerErr j i) := by
  have hDiff (j : ℕ) (hj : j<n) : |current j-∑ i∈range (m j),innerWork j i|≤
      currentErr j+∑ i∈range (m j),innerErr j i := by
    have hsum : |∑ i∈range (m j),(innerForecast j i-innerWork j i-innerForecast j (i+1))|≤
        ∑ i∈range (m j),innerErr j i := by
      calc
        _ ≤ ∑ i∈range (m j),|innerForecast j i-innerWork j i-innerForecast j (i+1)| := by
          simpa only [←Real.norm_eq_abs] using norm_sum_le _ _
        _ ≤ _ := sum_le_sum fun i hi=>hInner j hj i (mem_range.mp hi)
    have he : ∑ i∈range (m j),(innerForecast j i-innerWork j i-innerForecast j (i+1))=
        innerForecast j 0-∑ i∈range (m j),innerWork j i := by
      calc
        _ = ∑ i∈range (m j),((innerForecast j i-innerForecast j (i+1))-innerWork j i) := sum_congr rfl (fun _ _=>by ring)
        _ = _ := by rw [sum_sub_distrib,sum_range_sub',hEnd j hj,sub_zero]
    rw [he] at hsum
    calc
      _ = |(current j-innerForecast j 0)+(innerForecast j 0-∑ i∈range (m j),innerWork j i)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hStart j hj) hsum)
  apply frame_fine_telescope n forecast _ (fun j=>budget j+currentErr j+∑ i∈range (m j),innerErr j i)
  intro j hj
  calc
    _ = |(forecast j-current j-forecast (j+1))+(current j-∑ i∈range (m j),innerWork j i)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add (hOuter j hj) (hDiff j hj)).trans_eq (by ring))


end ChaosF.Proofs
