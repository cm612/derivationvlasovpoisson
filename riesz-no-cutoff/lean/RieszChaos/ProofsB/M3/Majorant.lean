module

public import RieszChaos.ProofsB.M3.SpatialTon

/-! A common majorant for phase jets with arbitrary velocity order. -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

noncomputable def mthree_major (α C r : ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (x y : Phase) (k : ℕ) (u : ℝ) : ℝ :=
  C * ((r+u)/r)^k *
    (r ^ (-α) * (if ‖(Φ (s+u) s x).1 - (Φ (s+u) s y).1‖ ≤ 2*r then 1 else 0) + r ^ (3-α))

noncomputable def mthree_cap (α C r h : ℝ) (k : ℕ) : ℝ :=
  C * ((r+h)/r)^k * (r ^ (-α) + r ^ (3-α))

theorem mthree_major_le {C r h u : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hu : u ∈ Icc 0 h)
    (α : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (x y : Phase) (k : ℕ) :
    mthree_major α C r Φ s x y k u ≤ mthree_cap α C r h k := by
  have hu0 := hu.1
  have hu1 := hu.2
  unfold mthree_major mthree_cap
  split
  · rw [mul_one]
    gcongr
  · rw [mul_zero, zero_add]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (add_le_add_right hu1 r) hr.le) k) hC)
      (le_add_of_nonneg_left (Real.rpow_nonneg hr.le (-α))) (by positivity)
      (mul_nonneg hC (pow_nonneg (div_nonneg (add_nonneg hr.le (hu0.trans hu1)) hr.le) _))

theorem mthree_major_nonneg {C r u : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hu : 0 ≤ u)
    (α : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (x y : Phase) (k : ℕ) :
    0 ≤ mthree_major α C r Φ s x y k u := by
  unfold mthree_major
  split <;> positivity

theorem mthree_major_zero {α C r : ℝ} (hr : 0 < r)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (x y : Phase) (u : ℝ) :
    mthree_major α C r Φ s x y 0 u = r * mthree_spatial_bound α C r Φ s x y u := by
  have h1 : r * r ^ (-1 - α) = r ^ (-α) := by
    rw [mul_comm, ← Real.rpow_add_one hr.ne', show -1 - α + 1 = -α by ring]
  have h2 : r * r ^ (2 - α) = r ^ (3-α) := by
    rw [mul_comm, ← Real.rpow_add_one hr.ne', show 2 - α + 1 = 3-α by ring]
  simp only [mthree_major, mthree_spatial_bound, indicator_apply, mem_ofPred_eq, position,
    pow_zero, mul_one, ← h1, ← h2]
  ring

theorem mthree_major_succ {α C r : ℝ} (hr : 0 < r)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (x y : Phase) (k : ℕ) (u : ℝ) :
    mthree_major α C r Φ s x y (k+1) u =
      ((r+u)/r)^k * varSupGradBound α C r Φ s x y u := by
  have he := mthree_major_zero (α := α) (C := C) hr Φ s x y u
  have h : varSupGradBound α C r Φ s x y u =
      (r+u) * mthree_spatial_bound α C r Φ s x y u := by
    unfold varSupGradBound mthree_spatial_bound
    ring
  calc
    _ = ((r+u)/r)^k * ((r+u)/r * mthree_major α C r Φ s x y 0 u) := by
      unfold mthree_major
      rw [pow_succ, pow_zero]
      ring
    _ = _ := by rw [he,h,← mul_assoc ((r+u)/r) r,div_mul_cancel₀ _ hr.ne']

end RieszChaos.ProofsB
