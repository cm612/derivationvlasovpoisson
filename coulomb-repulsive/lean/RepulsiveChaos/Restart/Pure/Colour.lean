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

open scoped Classical in
/-- Colourings fixed on a finite set `T`: exactly `2^(N - #T)` of them. -/
theorem colour_count_fix {N : ℕ} (T : Finset (Fin N)) (s : Fin N → Bool) :
    ∑ κ : Fin N → Bool, (if ∀ k ∈ T, κ k = s k then (1:ℝ) else 0) = 2^(N - T.card) := by
  let g : Fin N → Bool → ℝ := fun k b => if k ∈ T then (if b = s k then 1 else 0) else 1
  have hprod : ∀ κ : Fin N → Bool,
      (if ∀ k ∈ T, κ k = s k then (1:ℝ) else 0) = ∏ k, g k (κ k) := by
    intro κ
    by_cases h : ∀ k ∈ T, κ k = s k
    · rw [if_pos h]
      symm
      apply Finset.prod_eq_one
      intro k _
      by_cases hk : k ∈ T
      · simp [g, hk, h k hk]
      · simp [g, hk]
    · rw [if_neg h]
      push_neg at h
      obtain ⟨k, hk, hne⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [g, hk, hne])).symm
  have hsum : ∑ κ : Fin N → Bool, ∏ k, g k (κ k) = ∏ k, ∑ b : Bool, g k b := by
    have := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset Bool)) g
    rw [Fintype.piFinset_univ] at this
    exact this.symm
  have hcomp : ∏ k, ∑ b : Bool, g k b = ∏ k : Fin N, (if k ∈ T then (1:ℝ) else 2) := by
    apply Finset.prod_congr rfl
    intro k _
    rw [Fintype.sum_bool]
    by_cases hk : k ∈ T
    · simp only [g, hk, if_true]
      cases s k <;> simp
    · simp [g, hk]
      norm_num
  have hc : (Finset.univ.filter (fun k : Fin N => k ∉ T)) = Tᶜ := by
    ext k; simp
  have hpr : ∏ k : Fin N, (if k ∈ T then (1:ℝ) else 2) = 2^(N - T.card) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hc,
      Finset.card_compl, Fintype.card_fin]
  simp_rw [hprod]
  rw [hsum, hcomp, hpr]

open scoped Classical in
/-- (VT8a') Signed average with sources: in the signed test the coefficient of `i` is a sum over the sources `k` in the class of `i`, so the colour sum is
trilinear in the indicator of the colours.  For distinct `i, j, k` exactly `2^{N-3}` colourings have `κ i = κ k = true`, `κ j = false`; hence the factor `8`.
This is the version used by the assembly (`X i j k = g (Z i) (Z j) (C i k)`); the sources `k = j` are treated by `repeated_source_sum`. -/
theorem signed_colour_average_sources {N : ℕ} (hN : 2 ≤ N) (X : Fin N → Fin N → Fin N → ℝ)
    (good : (Fin N → Bool) → Prop) (b crude ε : ℝ) (hb : 0 ≤ b) (hcrude : 0 ≤ crude) (hε : 0 ≤ ε)
    (hgood : ∀ κ : (Fin N → Bool), good κ →
      |∑ i, ∑ j, ∑ k, (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)| ≤ b)
    (hall : ∀ κ : (Fin N → Bool),
      |∑ i, ∑ j, ∑ k, (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)| ≤ crude)
    (hbad : ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) ≤ ε*2^N) :
    |∑ i, ∑ j, ∑ k, (if i ≠ j ∧ k ≠ i ∧ k ≠ j then X i j k else 0)| ≤ 8*(b + ε*crude) := by
  -- the colour-by-colour identity, term by term
  have hterm : ∀ i j k : Fin N,
      ∑ κ : Fin N → Bool, (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)
        = (2:ℝ)^(N-3) * (if i ≠ j ∧ k ≠ i ∧ k ≠ j then X i j k else 0) := by
    intro i j k
    by_cases hd : i ≠ j ∧ k ≠ i ∧ k ≠ j
    · obtain ⟨hij, hki, hkj⟩ := hd
      let T : Finset (Fin N) := {i, j, k}
      let s : Fin N → Bool := fun x => decide (x ≠ j)
      have hcond : ∀ κ : Fin N → Bool,
          (κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i) ↔ ∀ x ∈ T, κ x = s x := by
        intro κ
        constructor
        · rintro ⟨h1, h2, h3, -, -⟩ x hx
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · simp [s, h1, hij]
          · simp [s, h2]
          · simp [s, h3, hkj]
        · intro h
          have h1 := h i (by simp [T])
          have h2 := h j (by simp [T])
          have h3 := h k (by simp [T])
          simp [s, hij, hkj] at h1 h2 h3
          exact ⟨h1, h2, h3, hij, hki⟩
      have hcard : T.card = 3 := Finset.card_eq_three.mpr ⟨i, j, k, hij, hki.symm, hkj.symm, rfl⟩
      have hfun : ∀ κ : Fin N → Bool,
          (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)
            = X i j k * (if ∀ x ∈ T, κ x = s x then (1:ℝ) else 0) := by
        intro κ
        by_cases h : ∀ x ∈ T, κ x = s x
        · rw [if_pos h, mul_one, if_pos ((hcond κ).2 h)]
        · rw [if_neg h, mul_zero, if_neg (fun hh => h ((hcond κ).1 hh))]
      simp_rw [hfun]
      rw [← Finset.mul_sum, colour_count_fix T s, hcard, if_pos ⟨hij, hki, hkj⟩]
      ring
    · rw [if_neg hd, mul_zero]
      apply Finset.sum_eq_zero
      intro κ _
      rw [if_neg]
      rintro ⟨-, h2, h3, hij, hki⟩
      apply hd
      refine ⟨hij, hki, ?_⟩
      intro hkj
      subst hkj
      rw [h2] at h3
      exact absurd h3 (by simp)
  -- swap the colour sum inside the index sums
  have hswap : ∑ κ : Fin N → Bool, ∑ i, ∑ j, ∑ k,
      (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)
        = ∑ i, ∑ j, ∑ k, ∑ κ : Fin N → Bool,
          (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
  have hid : ∑ κ : Fin N → Bool, ∑ i, ∑ j, ∑ k,
      (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)
        = (2:ℝ)^(N-3) * ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ k ≠ i ∧ k ≠ j then X i j k else 0) := by
    rw [hswap]
    simp only [hterm, Finset.mul_sum]
  -- bounds
  have hS : ∑ κ : Fin N → Bool, |∑ i, ∑ j, ∑ k,
      (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)|
        ≤ (2:ℝ)^N * b + ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) * crude := by
    have hpt : ∀ κ : Fin N → Bool, |∑ i, ∑ j, ∑ k,
        (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)|
          ≤ b + (if ¬ good κ then crude else 0) := by
      intro κ
      by_cases hg : good κ
      · rw [if_neg (not_not.mpr hg), add_zero]
        exact hgood κ hg
      · rw [if_pos hg]
        linarith [hall κ]
    calc ∑ κ : Fin N → Bool, |∑ i, ∑ j, ∑ k,
          (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)|
        ≤ ∑ κ : Fin N → Bool, (b + (if ¬ good κ then crude else 0)) :=
          Finset.sum_le_sum (fun κ _ => hpt κ)
      _ = (2:ℝ)^N * b + ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) * crude := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, nsmul_eq_mul]
          push_cast
          ring
  -- case N = 2: no distinct triple, the sum is empty
  rcases Nat.lt_or_ge N 3 with hlt | hge
  · obtain rfl : N = 2 := by omega
    have hempty : ∀ i j k : Fin 2, ¬ (i ≠ j ∧ k ≠ i ∧ k ≠ j) := by decide
    simp only [hempty, if_false, Finset.sum_const_zero, abs_zero]
    have : (0:ℝ) ≤ b := hb
    have : (0:ℝ) ≤ ε*crude := mul_nonneg hε hcrude
    linarith
  · have hpos : (0:ℝ) < 2^(N-3) := by positivity
    have h8 : (2:ℝ)^N = 8 * 2^(N-3) := by
      rw [show (8:ℝ) = 2^3 by norm_num, ← pow_add]
      congr 1
      omega
    refine le_of_mul_le_mul_right ?_ hpos
    have e : |(2:ℝ)^(N-3) * ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ k ≠ i ∧ k ≠ j then X i j k else 0)|
        = |∑ i, ∑ j, ∑ k, (if i ≠ j ∧ k ≠ i ∧ k ≠ j then X i j k else 0)| * 2^(N-3) := by
      rw [abs_mul, abs_of_pos hpos, mul_comm]
    calc |∑ i, ∑ j, ∑ k, (if i ≠ j ∧ k ≠ i ∧ k ≠ j then X i j k else 0)| * 2^(N-3)
        = |(2:ℝ)^(N-3) * ∑ i, ∑ j, ∑ k, (if i ≠ j ∧ k ≠ i ∧ k ≠ j then X i j k else 0)| := e.symm
      _ = |∑ κ : Fin N → Bool, ∑ i, ∑ j, ∑ k,
          (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)| := by
          rw [hid]
      _ ≤ ∑ κ : Fin N → Bool, |∑ i, ∑ j, ∑ k,
          (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (2:ℝ)^N * b + ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ) * crude := hS
      _ ≤ (2:ℝ)^N * b + ε*2^N*crude := by
          have := mul_le_mul_of_nonneg_right hbad hcrude
          linarith
      _ = 8*(b + ε*crude) * 2^(N-3) := by rw [h8]; ring

end RepulsiveChaos
