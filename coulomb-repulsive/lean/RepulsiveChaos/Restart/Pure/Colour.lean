module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace RepulsiveChaos
open Finset

/-- Count of colourings with `κ i = true` and `κ j = false`, for `i ≠ j`: exactly `2^(N-2)`. -/
theorem colour_count {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    ∑ κ : Fin N → Bool, (if κ i = true ∧ κ j = false then (1:ℝ) else 0) = 2^(N-2) := by
  classical
  let g : Fin N → Bool → ℝ := fun k b =>
    if k = i then (if b = true then 1 else 0) else if k = j then (if b = false then 1 else 0) else 1
  have hprod : ∀ κ : Fin N → Bool,
      (if κ i = true ∧ κ j = false then (1:ℝ) else 0) = ∏ k, g k (κ k) := by
    intro κ
    by_cases h : κ i = true ∧ κ j = false
    · rw [if_pos h]
      symm
      apply Finset.prod_eq_one
      intro k _
      by_cases hki : k = i
      · subst hki; simp [g, h.1]
      · by_cases hkj : k = j
        · subst hkj; simp [g, hki, h.2]
        · simp [g, hki, hkj]
    · rw [if_neg h]
      by_cases hi : κ i = true
      · have hj : κ j = true := by
          by_contra hj
          exact h ⟨hi, by simpa using hj⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, Ne.symm hij, hj])).symm
      · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi])).symm
  have hsum : ∑ κ : Fin N → Bool, ∏ k, g k (κ k) = ∏ k, ∑ b : Bool, g k b := by
    have := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset Bool)) g
    rw [Fintype.piFinset_univ] at this
    exact this.symm
  have hcomp : ∏ k, ∑ b : Bool, g k b = ∏ k : Fin N, (if k = i ∨ k = j then (1:ℝ) else 2) := by
    apply Finset.prod_congr rfl
    intro k _
    rw [Fintype.sum_bool]
    by_cases hki : k = i
    · subst hki; simp [g]
    · by_cases hkj : k = j
      · subst hkj; simp [g, hki]
      · simp [g, hki, hkj]; norm_num
  have hcard : (Finset.univ.filter (fun k : Fin N => ¬(k = i ∨ k = j))).card = N-2 := by
    have : (Finset.univ.filter (fun k : Fin N => ¬(k = i ∨ k = j))) = ({i,j} : Finset (Fin N))ᶜ := by
      ext k; simp
    rw [this, Finset.card_compl, Fintype.card_fin, Finset.card_pair hij]
  have hpr : ∏ k : Fin N, (if k = i ∨ k = j then (1:ℝ) else 2) = 2^(N-2) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard]
  simp_rw [hprod]
  rw [hsum, hcomp, hpr]

/-- (VT3) Colour averaging: each ordered pair `(i,j)`, `i ≠ j`, has `i` in the first and `j` in the second class for exactly `2^{N-2}` colourings. -/
theorem colour_average_identity {N : ℕ} (hN : 2 ≤ N) (X : Fin N → Fin N → ℝ) :
    ∑ κ : (Fin N → Bool), ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0) =
      (2:ℝ)^(N-2) * ∑ i, ∑ j, (if i ≠ j then X i j else 0) := by
  have h1 : ∑ κ : Fin N → Bool, ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0)
      = ∑ i, ∑ j, ∑ κ : Fin N → Bool, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hij : i = j
  · subst hij; simp
  · have hfun : ∀ κ : Fin N → Bool, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0)
        = X i j * (if κ i = true ∧ κ j = false then (1:ℝ) else 0) := by
      intro κ
      by_cases h : κ i = true ∧ κ j = false <;> simp [h, hij]
    simp_rw [hfun]
    rw [← Finset.mul_sum, colour_count hij, if_pos hij]
    ring

open scoped Classical in
/-- (VT8a) Signed average: if all but `ε 2^N` colourings give `|colour sum| ≤ b` and every colouring gives `≤ crude`, then `|Σ_{i≠j} X_ij| ≤ 4 (b + ε crude)` (VT3). -/
theorem signed_colour_average {N : ℕ} (hN : 2 ≤ N) (X : Fin N → Fin N → ℝ)
    (good : (Fin N → Bool) → Prop) (b crude ε : ℝ) (hb : 0 ≤ b) (hcrude : 0 ≤ crude) (hε : 0 ≤ ε)
    (hgood : ∀ κ : (Fin N → Bool), good κ → |∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0)| ≤ b)
    (hall : ∀ κ : (Fin N → Bool), |∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0)| ≤ crude)
    (hbad : ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) ≤ ε*2^N) :
    |∑ i, ∑ j, (if i ≠ j then X i j else 0)| ≤ 4*(b + ε*crude) := by
  classical
  have hid := colour_average_identity hN X
  have hpt : ∀ κ : Fin N → Bool,
      |∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0)|
        ≤ b + (if ¬ good κ then crude else 0) := by
    intro κ
    by_cases hg : good κ
    · rw [if_neg (not_not.mpr hg), add_zero]
      exact hgood κ hg
    · rw [if_pos hg]
      linarith [hall κ]
  have hS : ∑ κ : Fin N → Bool,
      |∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0)|
        ≤ (2:ℝ)^N * b + ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) * crude := by
    calc ∑ κ : Fin N → Bool, |∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0)|
        ≤ ∑ κ : Fin N → Bool, (b + (if ¬ good κ then crude else 0)) :=
          Finset.sum_le_sum (fun κ _ => hpt κ)
      _ = (2:ℝ)^N * b + ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) * crude := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, nsmul_eq_mul]
          push_cast
          ring
  have hpos : (0:ℝ) < 2^(N-2) := by positivity
  have h2N : (2:ℝ)^N = 4 * 2^(N-2) := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]
    congr 1
    omega
  refine le_of_mul_le_mul_right ?_ hpos
  have e : |(2:ℝ)^(N-2) * ∑ i, ∑ j, (if i ≠ j then X i j else 0)|
      = |∑ i, ∑ j, (if i ≠ j then X i j else 0)| * 2^(N-2) := by
    rw [abs_mul, abs_of_pos hpos, mul_comm]
  calc |∑ i, ∑ j, (if i ≠ j then X i j else 0)| * 2^(N-2)
      = |(2:ℝ)^(N-2) * ∑ i, ∑ j, (if i ≠ j then X i j else 0)| := e.symm
    _ = |∑ κ : (Fin N → Bool), ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0)| := by
        rw [hid]
    _ ≤ ∑ κ : Fin N → Bool, |∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then X i j else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ (2:ℝ)^N * b + ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) * crude := hS
    _ ≤ (2:ℝ)^N * b + ε*2^N*crude := by
        have := mul_le_mul_of_nonneg_right hbad hcrude
        linarith
    _ = 4*(b + ε*crude) * 2^(N-2) := by rw [h2N]; ring

end RepulsiveChaos
