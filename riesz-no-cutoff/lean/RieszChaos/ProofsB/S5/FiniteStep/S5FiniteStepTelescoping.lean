module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Canonical
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

open scoped BigOperators

namespace RieszChaos

/-! ## Iterated affine and forced-geometric bounds

Generic finite-step iteration lemmas used to keep constants uniform along a
finite window.  The first two are the abstract content of the local
recurrence `D_{t+1} ≤ 2 + K D_t`; the third handles an inhomogeneous
geometric forcing term `A q^t`. -/

/-- A sequence bounded at `0` by `D` and satisfying the affine one-step bound
`x(t+1) ≤ a + r x(t)` stays below `D` whenever `a + r D ≤ D`. -/
lemma affine_iterate_le {x : ℕ → ℝ} {a r D : ℝ}
    (hr : 0 ≤ r)
    (hstep : ∀ t : ℕ, x (t + 1) ≤ a + r * x t)
    (hD : a + r * D ≤ D) (hx0 : x 0 ≤ D) :
    ∀ t : ℕ, x t ≤ D := by
  intro t
  induction t with
  | zero => exact hx0
  | succ t ih =>
    calc x (t + 1) ≤ a + r * x t := hstep t
      _ ≤ a + r * D := by
          have hmul := mul_le_mul_of_nonneg_left ih hr
          linarith
      _ ≤ D := hD

/-- Explicit fixed-point form of the affine iteration: with `r < 1`, the
sequence is bounded by `a/(1-r) + r^t max 0 (x 0 - a/(1-r))`. -/
lemma affine_iterate_le_fixed_point {x : ℕ → ℝ} {a r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ t : ℕ, x (t + 1) ≤ a + r * x t) :
    ∀ t : ℕ, x t ≤ a / (1 - r) + r ^ t * max 0 (x 0 - a / (1 - r)) := by
  have hden : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  let c : ℝ := a / (1 - r)
  let M : ℝ := max 0 (x 0 - c)
  have hc : a + r * c = c := by
    dsimp [c]
    field_simp [hden]
    ring
  intro t
  induction t with
  | zero =>
      have hM : x 0 - c ≤ M := le_max_right _ _
      simp only [pow_zero, one_mul]
      linarith [le_max_right 0 (x 0 - c), le_max_left 0 (x 0 - c)]
  | succ t ih =>
      calc x (t + 1) ≤ a + r * x t := hstep t
        _ ≤ a + r * (c + r ^ t * M) := by
            have hmul := mul_le_mul_of_nonneg_left ih hr0
            linarith
        _ = c + r ^ (t + 1) * M := by
            rw [pow_succ]
            calc a + r * (c + r ^ t * M) = (a + r * c) + r ^ t * M * r := by ring
              _ = c + r ^ t * M * r := by rw [hc]
              _ = c + r * r ^ t * M := by ring
              _ = c + r ^ (t + 1) * M := by ring

/-- Inhomogeneous geometric contraction: if `e(t+1) ≤ B e(t) + A q^t` with
`0 ≤ B < r`, `0 ≤ q ≤ r` and `A ≥ 0`, then
`e(t) ≤ (max 0 (e 0) + A/(r-B)) r^t`.  This covers both the homogeneous
case and equal-rate forcing (`q = B`) by allowing any strictly larger rate
`r`. -/
lemma geometric_forcing_iterate_le {e : ℕ → ℝ} {A B q r : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hBr : B < r) (hqr : q ≤ r)
    (hstep : ∀ t : ℕ, e (t + 1) ≤ B * e t + A * q ^ t) :
    ∀ t : ℕ, e t ≤ (max 0 (e 0) + A / (r - B)) * r ^ t := by
  let C : ℝ := max 0 (e 0) + A / (r - B)
  have hgap : 0 < r - B := sub_pos.mpr hBr
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ max 0 (e 0) := le_max_left _ _
    have h2 : 0 ≤ A / (r - B) := div_nonneg hA hgap.le
    dsimp [C]
    positivity
  have hCge : e 0 ≤ C := by
    have h1 : e 0 ≤ max 0 (e 0) := le_max_right _ _
    have h2 : 0 ≤ A / (r - B) := div_nonneg hA hgap.le
    dsimp [C]
    linarith
  have hforce : A ≤ (r - B) * C := by
    have hle : A / (r - B) ≤ C := by
      have h1 : 0 ≤ max 0 (e 0) := le_max_left _ _
      dsimp [C]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle hgap.le
    rwa [mul_div_cancel₀ A hgap.ne'] at hmul
  intro t
  induction t with
  | zero => simpa using hCge
  | succ t ih =>
      have hqt : q ^ t ≤ r ^ t := pow_le_pow_left₀ hq hqr t
      have hmul1 : B * e t ≤ B * (C * r ^ t) :=
        mul_le_mul_of_nonneg_left ih hB
      have hmul2 : A * q ^ t ≤ A * r ^ t :=
        mul_le_mul_of_nonneg_left hqt hA
      have hBC : B * C + A ≤ r * C := by
        nlinarith [hforce]
      calc e (t + 1) ≤ B * e t + A * q ^ t := hstep t
        _ ≤ B * (C * r ^ t) + A * r ^ t := by linarith
        _ = (B * C + A) * r ^ t := by ring
        _ ≤ (r * C) * r ^ t := by
            exact mul_le_mul_of_nonneg_right hBC (pow_nonneg hr t)
        _ = C * r ^ (t + 1) := by rw [pow_succ]; ring

/-! ## Finite telescoping of geometric steps -/

lemma sum_range_sub_eq_telescope {E : Type*} [AddCommGroup E]
    (F : ℕ → E) (m k : ℕ) :
    ∑ t ∈ Finset.range k, (F (m + t + 1) - F (m + t)) = F (m + k) - F m := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : m + (k + 1) = m + k + 1 := by omega
      rw [h1]
      abel

/-- Finite geometric telescoping in a normed group: if successive differences
decay like `K L^t`, the difference of the `m`-th and `(m+k)`-th terms is at
most `K L^m (1 - L^k)/(1-L)`. -/
lemma norm_sub_le_geometric_telescope {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → E} {K L : ℝ}
    (_hK : 0 ≤ K) (_hL0 : 0 ≤ L) (hL1 : L < 1)
    (hstep : ∀ t : ℕ, ‖F (t + 1) - F t‖ ≤ K * L ^ t) :
    ∀ m k : ℕ, ‖F (m + k) - F m‖ ≤ K * L ^ m * (1 - L ^ k) / (1 - L) := by
  intro m k
  have hden : 0 < 1 - L := sub_pos.mpr hL1
  rw [← sum_range_sub_eq_telescope F m k]
  calc ‖∑ t ∈ Finset.range k, (F (m + t + 1) - F (m + t))‖
      ≤ ∑ t ∈ Finset.range k, ‖F (m + t + 1) - F (m + t)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ t ∈ Finset.range k, K * L ^ (m + t) := by
        refine Finset.sum_le_sum fun t _ => ?_
        exact hstep (m + t)
    _ = K * L ^ m * ∑ t ∈ Finset.range k, L ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [pow_add]
        ring
    _ = K * L ^ m * (1 - L ^ k) / (1 - L) := by
        rw [geom_sum_eq (ne_of_lt hL1) k]
        have hLne : L - 1 ≠ 0 := by linarith
        field_simp [hden.ne', hLne]
        ring

/-- Convenient tail-free form: `‖F n - F m‖ ≤ K L^m/(1-L)` for `m ≤ n`. -/
lemma norm_sub_le_geometric_bound {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → E} {K L : ℝ}
    (hK : 0 ≤ K) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hstep : ∀ t : ℕ, ‖F (t + 1) - F t‖ ≤ K * L ^ t)
    {m n : ℕ} (hmn : m ≤ n) :
    ‖F n - F m‖ ≤ K * L ^ m / (1 - L) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h := norm_sub_le_geometric_telescope hK hL0 hL1 hstep m k
  have hden : 0 < 1 - L := sub_pos.mpr hL1
  have hpow : 0 ≤ L ^ k := pow_nonneg hL0 k
  have hfac : 0 ≤ K * L ^ m := mul_nonneg hK (pow_nonneg hL0 m)
  have h1 : 1 - L ^ k ≤ 1 := by linarith
  have hmul : K * L ^ m * (1 - L ^ k) ≤ K * L ^ m * 1 :=
    mul_le_mul_of_nonneg_left h1 hfac
  calc ‖F (m + k) - F m‖ ≤ K * L ^ m * (1 - L ^ k) / (1 - L) := h
    _ ≤ K * L ^ m * 1 / (1 - L) := by
        exact div_le_div_of_nonneg_right hmul hden.le
    _ = K * L ^ m / (1 - L) := by ring

/-- Symmetric finite-tail form in terms of `min m n`. -/
lemma norm_sub_le_geometric_bound_min {E : Type*} [NormedAddCommGroup E]
    {F : ℕ → E} {K L : ℝ}
    (hK : 0 ≤ K) (hL0 : 0 ≤ L) (hL1 : L < 1)
    (hstep : ∀ t : ℕ, ‖F (t + 1) - F t‖ ≤ K * L ^ t) (m n : ℕ) :
    ‖F n - F m‖ ≤ K * L ^ (min m n) / (1 - L) := by
  rcases le_total m n with hmn | hnm
  · simpa [min_eq_left hmn] using
      norm_sub_le_geometric_bound hK hL0 hL1 hstep hmn
  · rw [norm_sub_rev]
    simpa [min_eq_right hnm] using
      norm_sub_le_geometric_bound hK hL0 hL1 hstep hnm

/-! ## Product telescoping -/

/-- Product telescoping: if all `a i ≥ -1`, then
`|∏ (1 + a i) - 1| ≤ exp (∑ |a i|) - 1`. -/
lemma abs_prod_one_add_sub_one_le_exp {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, -1 ≤ a i) :
    |(∏ i ∈ s, (1 + a i)) - 1| ≤ Real.exp (∑ i ∈ s, |a i|) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hai : -1 ≤ a i := ha i (Finset.mem_insert_self i s)
      have has : ∀ j ∈ s, -1 ≤ a j := fun j hj => ha j (Finset.mem_insert_of_mem hj)
      have hnonneg : ∀ j ∈ s, 0 ≤ 1 + a j := fun j hj => by linarith [has j hj]
      have hprod0 : 0 ≤ ∏ j ∈ s, (1 + a j) :=
        Finset.prod_nonneg hnonneg
      have hprod_le : (∏ j ∈ s, (1 + a j)) ≤
          Real.exp (∑ j ∈ s, |a j|) := by
        calc (∏ j ∈ s, (1 + a j))
            ≤ ∏ j ∈ s, Real.exp |a j| := by
              refine Finset.prod_le_prod₀ hnonneg fun j hj => ?_
              have hle : |a j| + 1 ≤ Real.exp |a j| := Real.add_one_le_exp _
              have h1 : 1 + a j ≤ |a j| + 1 := by
                have := le_abs_self (a j)
                linarith
              exact h1.trans hle
          _ = Real.exp (∑ j ∈ s, |a j|) := by
              rw [Real.exp_sum]
      have hP : |(∏ j ∈ s, (1 + a j)) - 1| ≤
          Real.exp (∑ j ∈ s, |a j|) - 1 := ih has
      have hsum : ∑ j ∈ insert i s, |a j| = |a i| + ∑ j ∈ s, |a j| := by
        rw [Finset.sum_insert hi]
      have hmain := abs_add_le ((∏ j ∈ s, (1 + a j)) - 1)
        (a i * (∏ j ∈ s, (1 + a j)))
      have hrewrite :
          (∏ j ∈ insert i s, (1 + a j)) - 1 =
            ((∏ j ∈ s, (1 + a j)) - 1) + a i * (∏ j ∈ s, (1 + a j)) := by
        rw [Finset.prod_insert hi]
        ring
      rw [hrewrite, hsum]
      have hstep1 : |((∏ j ∈ s, (1 + a j)) - 1) + a i * (∏ j ∈ s, (1 + a j))| ≤
          (Real.exp (∑ j ∈ s, |a j|) - 1) + |a i| * Real.exp (∑ j ∈ s, |a j|) := by
        calc _ ≤ |(∏ j ∈ s, (1 + a j)) - 1| +
              |a i * (∏ j ∈ s, (1 + a j))| := abs_add_le _ _
          _ = |(∏ j ∈ s, (1 + a j)) - 1| +
              |a i| * |∏ j ∈ s, (1 + a j)| := by rw [abs_mul]
          _ = |(∏ j ∈ s, (1 + a j)) - 1| +
              |a i| * (∏ j ∈ s, (1 + a j)) := by rw [abs_of_nonneg hprod0]
          _ ≤ (Real.exp (∑ j ∈ s, |a j|) - 1) +
              |a i| * Real.exp (∑ j ∈ s, |a j|) := by
              gcongr
      refine hstep1.trans ?_
      have hexp : (1 + |a i|) * Real.exp (∑ j ∈ s, |a j|) ≤
          Real.exp |a i| * Real.exp (∑ j ∈ s, |a j|) := by
        gcongr
        have h := le_abs_self (a i)
        have := Real.add_one_le_exp |a i|
        linarith
      have hrewrite2 : Real.exp (∑ j ∈ s, |a j|) - 1 +
            |a i| * Real.exp (∑ j ∈ s, |a j|) =
          (1 + |a i|) * Real.exp (∑ j ∈ s, |a j|) - 1 := by ring
      rw [hrewrite2, Real.exp_add]
      linarith [hexp]

end RieszChaos
