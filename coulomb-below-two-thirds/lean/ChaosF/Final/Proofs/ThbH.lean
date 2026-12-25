module

public import ChaosF.Final.Proofs.ThbF

/-! # Thermal part, B4 (partial): the regularised kernel `W_r` and the diagonal restoration.

`W_r(x) = (|x|^2 + r^2)^{-1/2}` (TeX `I:coretails`).  Proved here: `0 <= W_r <= 1/r`, and the finite-sum
lemma which restores the diagonal: for a symmetric kernel with nonnegative total quadratic form `sum_{i,j} X_ij`,
the half sum `sum_{i<j} X_ij` is at least `-(N M)/2` when `|X_ij| <= M`.  The positive definiteness of the centred
kernel of `W_r` (`thb_W_PD`) and the lower tail (`thb_lower_tail`) are left open, see the notes at the end. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- The regularised kernel `W_r(z, z') = (|x - x'|^2 + r^2)^{-1/2}` on phase space. -/
noncomputable def thb_W (r : ℝ) (z z' : Phase) : ℝ :=
  (‖z.1 - z'.1‖ ^ 2 + r ^ 2) ^ (-(1 / 2 : ℝ))

lemma thb_W_nonneg (r : ℝ) (z z' : Phase) : 0 ≤ thb_W r z z' :=
  Real.rpow_nonneg (by positivity) _

lemma thb_W_le_inv {r : ℝ} (hr : 0 < r) (z z' : Phase) : thb_W r z z' ≤ 1 / r := by
  unfold thb_W
  have h1 : (r ^ 2) ≤ ‖z.1 - z'.1‖ ^ 2 + r ^ 2 := by nlinarith [sq_nonneg ‖z.1 - z'.1‖]
  have h2 : (‖z.1 - z'.1‖ ^ 2 + r ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (r ^ 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
  have h3 : (r ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / r := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le, one_div]
  linarith

/-- Restoring the diagonal: `sum_{i,j} X_ij = 2 sum_{i<j} X_ij + sum_i X_ii` for symmetric `X`. -/
lemma thb_sum_split {N : ℕ} (X : Fin N → Fin N → ℝ) (hX : ∀ i j, X i j = X j i) :
    ∑ i, ∑ j, X i j = 2 * (∑ i, ∑ j ∈ Finset.Ioi i, X i j) + ∑ i, X i i := by
  have hpt : ∀ i j : Fin N, X i j = (if i < j then X i j else 0) + (if j < i then X i j else 0) +
      (if i = j then X i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have h1 : ∑ i, ∑ j, X i j = ∑ i, ∑ j, ((if i < j then X i j else 0) + (if j < i then X i j else 0) +
      (if i = j then X i j else 0)) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
  have h2 : ∑ i, ∑ j, (if j < i then X i j else 0) = ∑ i, ∑ j, (if i < j then X i j else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hX j i]
  have h3 : ∑ i, ∑ j, (if i = j then X i j else 0) = ∑ i, X i i := by
    simp
  have h4 : ∀ i : Fin N, ∑ j, (if i < j then X i j else 0) = ∑ j ∈ Finset.Ioi i, X i j := by
    intro i
    rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
  rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [h2, h3]
  simp only [h4]
  ring

/-- Lower bound for the half sum of a symmetric bounded kernel with nonnegative total quadratic form. -/
lemma thb_pairsum_lower {N : ℕ} (X : Fin N → Fin N → ℝ) (hX : ∀ i j, X i j = X j i) {M : ℝ}
    (hM : ∀ i j, |X i j| ≤ M) (hPD : 0 ≤ ∑ i, ∑ j, X i j) :
    -(N * M) / 2 ≤ ∑ i, ∑ j ∈ Finset.Ioi i, X i j := by
  have hsplit := thb_sum_split X hX
  have hdiag : ∑ i, X i i ≤ N * M := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => (abs_le.1 (hM i i)).2)
    simpa using h
  linarith

end ChaosF
