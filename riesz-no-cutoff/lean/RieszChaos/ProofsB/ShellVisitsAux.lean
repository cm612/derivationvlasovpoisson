module

public import Mathlib

/-!
# Arithmetic and time-partition toolkit for the shell visit estimate

Kernel-independent helpers for `ProofsB/ShellVisits.lean` and
`ProofsB/ShellTime.lean` (TeX `eq:visits` and the time-partition argument of
TeX 383--455).  This file imports only Mathlib.

## Convention at zero time separation

In TeX `eq:visits` the minimum is `min (a^3) (b^3) (a^3 b^3 / u^3)` where
`u = |r - r'|`, and at `u = 0` the quotient is `+∞`.  In Lean real division
satisfies `x / 0 = 0`, so the literal expression `min (a^3) (a^6 / |r-r'|^3)`
collapses to `0` at `r = r'`, which would make a pointwise bound false (the
visit set is not null).  The definitions below therefore make the `u = 0`
branch explicit; all later lemmas hold for this piecewise form.
-/

@[expose] public section

namespace RieszChaos.ProofsB

open Real

/-! ## The visit minimum -/

/-- TeX `eq:visits` with two radii `a`, `b` and time separation `u ≥ 0`.
At `u = 0` the quotient is read as `+∞`. -/
noncomputable def visitBound2 (a b u : ℝ) : ℝ :=
  if u = 0 then min (a ^ 3) (b ^ 3)
  else min (a ^ 3) (min (b ^ 3) (a ^ 3 * b ^ 3 / u ^ 3))

/-- Equal-radius visit bound `min(a^3, a^6/u^3)`, equal to `a^3` at `u = 0`. -/
noncomputable def visitBound (a u : ℝ) : ℝ :=
  if u = 0 then a ^ 3 else min (a ^ 3) (a ^ 6 / u ^ 3)

/-- Lean-specific warning: the literal expression `min (a^3) (a^6 / 0^3)`
collapses to `0` because real division by zero is zero. -/
theorem min_div_zero_collapse {a : ℝ} (ha : 0 ≤ a) :
    min (a ^ 3) (a ^ 6 / (0 : ℝ) ^ 3) = 0 := by
  have h0 : (0 : ℝ) ^ 3 = 0 := by norm_num
  rw [h0, div_zero, min_eq_right (by positivity)]

theorem visitBound_zero (a : ℝ) : visitBound a 0 = a ^ 3 := by
  simp [visitBound]

theorem visitBound_of_ne {a u : ℝ} (hu : u ≠ 0) :
    visitBound a u = min (a ^ 3) (a ^ 6 / u ^ 3) := by
  simp [visitBound, hu]

theorem visitBound_two_eq (a u : ℝ) : visitBound a u = visitBound2 a a u := by
  unfold visitBound visitBound2
  split_ifs with hu
  · rw [min_self]
  · have h : a ^ 3 * a ^ 3 = a ^ 6 := by ring
    rw [h, ← min_assoc, min_self]

theorem visitBound_nonneg {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    0 ≤ visitBound a u := by
  unfold visitBound
  split_ifs with h
  · positivity
  · exact le_min (by positivity) (by positivity)

theorem visitBound_le_cube {a u : ℝ} (_ha : 0 ≤ a) (_hu : 0 ≤ u) :
    visitBound a u ≤ a ^ 3 := by
  unfold visitBound
  split_ifs with h
  · exact le_rfl
  · exact min_le_left _ _

theorem visitBound_le_ratio {a u : ℝ} (_ha : 0 ≤ a) (hu : 0 < u) :
    visitBound a u ≤ a ^ 6 / u ^ 3 := by
  unfold visitBound
  rw [ite_eq_right hu.ne']
  exact min_le_right _ _

/-- For `u ≤ a` the minimum is `a^3`. -/
theorem visitBound_eq_cube_of_le {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (h : u ≤ a) :
    visitBound a u = a ^ 3 := by
  rw [visitBound_of_ne hu.ne']
  apply min_eq_left
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < u ^ 3)]
  have h3 : u ^ 3 ≤ a ^ 3 := by
    simpa using pow_le_pow_left₀ hu.le h (3 : ℕ)
  calc a ^ 3 * u ^ 3 ≤ a ^ 3 * a ^ 3 := by gcongr
    _ = a ^ 6 := by ring

/-- For `a ≤ u` the minimum is `a^6 / u^3`. -/
theorem visitBound_eq_ratio_of_le {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (h : a ≤ u) :
    visitBound a u = a ^ 6 / u ^ 3 := by
  rw [visitBound_of_ne hu.ne']
  apply min_eq_right
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < u ^ 3)]
  have h3 : a ^ 3 ≤ u ^ 3 := by
    simpa using pow_le_pow_left₀ ha.le h (3 : ℕ)
  calc a ^ 6 = a ^ 3 * a ^ 3 := by ring
    _ ≤ a ^ 3 * u ^ 3 := by gcongr

theorem visitBound_mono_a {a b u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hu : 0 ≤ u) :
    visitBound a u ≤ visitBound b u := by
  unfold visitBound
  split_ifs with h
  · simpa using pow_le_pow_left₀ ha hab (3 : ℕ)
  · apply min_le_min (pow_le_pow_left₀ ha hab (3 : ℕ))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab 6) (by positivity)

theorem visitBound_antitone_u {a u v : ℝ} (_ha : 0 ≤ a) (hu : 0 < u) (huv : u ≤ v) :
    visitBound a v ≤ visitBound a u := by
  have hv : 0 < v := hu.trans_le huv
  rw [visitBound_of_ne hv.ne', visitBound_of_ne hu.ne']
  apply min_le_min le_rfl
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < v ^ 3) (by positivity : (0 : ℝ) < u ^ 3)]
  have h3 : u ^ 3 ≤ v ^ 3 := by
    simpa using pow_le_pow_left₀ hu.le huv (3 : ℕ)
  calc a ^ 6 * u ^ 3 ≤ a ^ 6 * v ^ 3 := by gcongr

/-- Packaging: a bound by both branches gives a bound by the minimum. -/
theorem le_mul_visitBound {p C a u : ℝ} (hC : 0 ≤ C) (hp : p ≤ C * a ^ 3)
    (hpu : u ≠ 0 → p ≤ C * (a ^ 6 / u ^ 3)) : p ≤ C * visitBound a u := by
  unfold visitBound
  split_ifs with hu
  · simpa using hp
  · rw [mul_min_of_nonneg _ _ hC]
    exact le_min hp (hpu hu)

/-- Two-constant packaging: a bound with a cube constant `C₁` and a ratio
constant `C₂` is a bound by `max C₁ C₂` times the visit minimum. -/
theorem le_mul_visitBound_of_bounds {p C₁ C₂ a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (h1 : 0 ≤ C₁) (_h2 : 0 ≤ C₂) (hp1 : p ≤ C₁ * a ^ 3)
    (hp2 : u ≠ 0 → p ≤ C₂ * (a ^ 6 / u ^ 3)) :
    p ≤ max C₁ C₂ * visitBound a u := by
  have hC : 0 ≤ max C₁ C₂ := le_trans h1 (le_max_left C₁ C₂)
  have hnonneg3 : 0 ≤ a ^ 3 := by positivity
  have hnonneg6 : 0 ≤ a ^ 6 / u ^ 3 :=
    div_nonneg (pow_nonneg ha 6) (pow_nonneg hu 3)
  refine le_mul_visitBound hC ?_ ?_
  · calc p ≤ C₁ * a ^ 3 := hp1
      _ ≤ max C₁ C₂ * a ^ 3 := by gcongr; exact le_max_left C₁ C₂
  · intro hu
    calc p ≤ C₂ * (a ^ 6 / u ^ 3) := hp2 hu
      _ ≤ max C₁ C₂ * (a ^ 6 / u ^ 3) := by gcongr; exact le_max_right C₁ C₂

/-- The min bound is equivalent to the pair of branch bounds. -/
theorem visitBound_iff_branches {p C a u : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    p ≤ C * visitBound a u ↔
      p ≤ C * a ^ 3 ∧ (u ≠ 0 → p ≤ C * (a ^ 6 / u ^ 3)) := by
  constructor
  · intro h
    refine ⟨h.trans ?_, ?_⟩
    · exact mul_le_mul_of_nonneg_left (visitBound_le_cube ha hu) hC
    · intro hune
      have hpos : 0 < u := lt_of_le_of_ne hu (Ne.symm hune)
      exact h.trans (mul_le_mul_of_nonneg_left (visitBound_le_ratio ha hpos) hC)
  · rintro ⟨h1, h2⟩
    exact le_mul_visitBound hC h1 h2

/-! ## Two-radius variants (TeX `eq:visits` as stated) -/

theorem visitBound2_le_cube_left {a b u : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hu : 0 ≤ u) :
    visitBound2 a b u ≤ a ^ 3 := by
  unfold visitBound2
  split_ifs with h
  · exact min_le_left _ _
  · exact min_le_left _ _

theorem visitBound2_le_cube_right {a b u : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hu : 0 ≤ u) :
    visitBound2 a b u ≤ b ^ 3 := by
  unfold visitBound2
  split_ifs with h
  · exact min_le_right _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)

theorem visitBound2_le_ratio {a b u : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hu : 0 < u) :
    visitBound2 a b u ≤ a ^ 3 * b ^ 3 / u ^ 3 := by
  unfold visitBound2
  rw [ite_eq_right hu.ne']
  exact (min_le_right _ _).trans (min_le_right _ _)

/-- For `u ≤ min a b` the quotient dominates both cubes. -/
theorem visitBound2_eq_cubes_of_le {a b u : ℝ} (_ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (h : u ≤ min a b) :
    visitBound2 a b u = min (a ^ 3) (b ^ 3) := by
  have hua : u ≤ a := (le_min_iff.mp h).1
  have hub : u ≤ b := (le_min_iff.mp h).2
  rw [visitBound2, ite_eq_right hu.ne']
  have h3b : u ^ 3 ≤ b ^ 3 := by simpa using pow_le_pow_left₀ hu.le hub (3 : ℕ)
  have hle_b : b ^ 3 ≤ a ^ 3 * b ^ 3 / u ^ 3 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < u ^ 3)]
    calc b ^ 3 * u ^ 3 ≤ b ^ 3 * a ^ 3 := by gcongr
      _ = a ^ 3 * b ^ 3 := by ring
  rw [min_eq_left hle_b]

/-- For `u ≥ max a b` the quotient dominates neither cube and the minimum is the quotient. -/
theorem visitBound2_eq_ratio_of_le {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (h : max a b ≤ u) :
    visitBound2 a b u = a ^ 3 * b ^ 3 / u ^ 3 := by
  have hua : a ≤ u := (le_max_left a b).trans h
  have hub : b ≤ u := (le_max_right a b).trans h
  rw [visitBound2, ite_eq_right hu.ne']
  have h3a : a ^ 3 ≤ u ^ 3 := by simpa using pow_le_pow_left₀ ha.le hua (3 : ℕ)
  have h3b : b ^ 3 ≤ u ^ 3 := by simpa using pow_le_pow_left₀ hb.le hub (3 : ℕ)
  have hle_b : a ^ 3 * b ^ 3 / u ^ 3 ≤ b ^ 3 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < u ^ 3)]
    calc a ^ 3 * b ^ 3 = b ^ 3 * a ^ 3 := by ring
      _ ≤ b ^ 3 * u ^ 3 := by gcongr
  have hle_a : a ^ 3 * b ^ 3 / u ^ 3 ≤ a ^ 3 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < u ^ 3)]
    calc a ^ 3 * b ^ 3 = a ^ 3 * b ^ 3 := rfl
      _ ≤ a ^ 3 * u ^ 3 := by gcongr
  rw [min_eq_right hle_b, min_eq_right hle_a]

/-- Two-constant packaging for the general two-radius minimum. -/
theorem le_mul_visitBound2_of_bounds {p C₁ C₂ C₃ a b u : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (h1 : 0 ≤ C₁) (_h2 : 0 ≤ C₂) (_h3 : 0 ≤ C₃)
    (hp1 : p ≤ C₁ * a ^ 3) (hp2 : p ≤ C₂ * b ^ 3)
    (hp3 : u ≠ 0 → p ≤ C₃ * (a ^ 3 * b ^ 3 / u ^ 3)) :
    p ≤ max C₁ (max C₂ C₃) * visitBound2 a b u := by
  have hC : 0 ≤ max C₁ (max C₂ C₃) := le_trans h1 (le_max_left _ _)
  have hmax2 : C₂ ≤ max C₁ (max C₂ C₃) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hmax3 : C₃ ≤ max C₁ (max C₂ C₃) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hmax1 : C₁ ≤ max C₁ (max C₂ C₃) := le_max_left _ _
  have hnonneg : 0 ≤ a ^ 3 * b ^ 3 / u ^ 3 :=
    div_nonneg (mul_nonneg (pow_nonneg ha 3) (pow_nonneg hb 3)) (pow_nonneg hu 3)
  unfold visitBound2
  split_ifs with hu
  · rw [mul_min_of_nonneg _ _ hC]
    apply le_min
    · calc p ≤ C₁ * a ^ 3 := hp1
        _ ≤ max C₁ (max C₂ C₃) * a ^ 3 := by gcongr
    · calc p ≤ C₂ * b ^ 3 := hp2
        _ ≤ max C₁ (max C₂ C₃) * b ^ 3 := by gcongr
  · rw [mul_min_of_nonneg _ _ hC]
    apply le_min
    · calc p ≤ C₁ * a ^ 3 := hp1
        _ ≤ max C₁ (max C₂ C₃) * a ^ 3 := by gcongr
    · rw [mul_min_of_nonneg _ _ hC]
      apply le_min
      · calc p ≤ C₂ * b ^ 3 := hp2
          _ ≤ max C₁ (max C₂ C₃) * b ^ 3 := by gcongr
      · calc p ≤ C₃ * (a ^ 3 * b ^ 3 / u ^ 3) := hp3 hu
          _ ≤ max C₁ (max C₂ C₃) * (a ^ 3 * b ^ 3 / u ^ 3) := by gcongr

/-! ## Time partition into `u₀` cells -/

/-- Number of cells of length `u₀` used to cover a bounded interval
(`⌈L/u₀⌉+1` so that the endpoint case `L/u₀ ∈ ℕ` is covered). -/
noncomputable def cellCount (u₀ L : ℝ) : ℕ := Nat.ceil (L / u₀) + 1

theorem cellCount_pos (u₀ L : ℝ) : 0 < cellCount u₀ L := Nat.succ_pos _

/-- Every `x ∈ [0, L]` falls in a cell `[k u₀, (k+1) u₀]` with `k < cellCount u₀ L`. -/
theorem exists_cell_mem {u₀ L x : ℝ} (hu₀ : 0 < u₀) (hx0 : 0 ≤ x) (hxL : x ≤ L) :
    ∃ k : ℕ, k < cellCount u₀ L ∧
      x ∈ Set.Icc ((k : ℝ) * u₀) (((k : ℝ) + 1) * u₀) := by
  refine ⟨⌊x / u₀⌋₊, ?_, ?_, ?_⟩
  · unfold cellCount
    have hfloor : (⌊x / u₀⌋₊ : ℝ) ≤ x / u₀ := Nat.floor_le (by positivity)
    have hx : x / u₀ ≤ L / u₀ := by gcongr
    have hceil : L / u₀ ≤ (Nat.ceil (L / u₀) : ℝ) := Nat.le_ceil _
    have hlt : (⌊x / u₀⌋₊ : ℝ) < (Nat.ceil (L / u₀) : ℝ) + 1 := by linarith
    exact_mod_cast hlt
  · show ((⌊x / u₀⌋₊ : ℕ) : ℝ) * u₀ ≤ x
    have h := Nat.floor_le (by positivity : (0 : ℝ) ≤ x / u₀)
    rw [le_div_iff₀ hu₀] at h
    exact h
  · show x ≤ (((⌊x / u₀⌋₊ : ℕ) : ℝ) + 1) * u₀
    have h : x / u₀ < (⌊x / u₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hu₀] at h
    exact le_of_lt h

/-- The covering of `[0, L]` by the `cellCount u₀ L` intervals. -/
theorem Icc_subset_iUnion_cells {u₀ L : ℝ} (hu₀ : 0 < u₀) (_hL : 0 ≤ L) :
    Set.Icc (0 : ℝ) L ⊆
      ⋃ k ∈ Set.Iio (cellCount u₀ L),
        Set.Icc ((k : ℝ) * u₀) (((k : ℝ) + 1) * u₀) := by
  intro x hx
  obtain ⟨k, hk, hmem⟩ := exists_cell_mem hu₀ hx.1 hx.2
  exact Set.mem_biUnion hk hmem

/-- Two points in the same cell differ by at most `u₀`. -/
theorem abs_sub_le_of_mem_cell {u₀ x y : ℝ} {k : ℕ}
    (hx : x ∈ Set.Icc ((k : ℝ) * u₀) (((k : ℝ) + 1) * u₀))
    (hy : y ∈ Set.Icc ((k : ℝ) * u₀) (((k : ℝ) + 1) * u₀)) :
    |x - y| ≤ u₀ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- The short single-piece case: points of `[0, s]` with `s ≤ u₀` differ by at
most `u₀`. -/
theorem abs_sub_le_of_mem_Icc {s u₀ x y : ℝ} (hs : s ≤ u₀)
    (hx : x ∈ Set.Icc (0 : ℝ) s) (hy : y ∈ Set.Icc (0 : ℝ) s) : |x - y| ≤ u₀ := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Cell-count arithmetic: `cellCount u₀ L ≤ L/u₀ + 2`. -/
theorem cellCount_le {u₀ L : ℝ} (hu₀ : 0 < u₀) (hL : 0 ≤ L) :
    (cellCount u₀ L : ℝ) ≤ L / u₀ + 2 := by
  unfold cellCount
  have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ L / u₀)
  have h' : (Nat.ceil (L / u₀) : ℝ) < L / u₀ + 1 := h
  push_cast
  linarith

/-- Cell-count arithmetic for a short partition:
`⌈L/u₀⌉ √u₀ ≤ 2 √L √(L/u₀)` when `0 < u₀ ≤ L`. -/
theorem ceil_mul_sqrt_le {u₀ L : ℝ} (hu₀ : 0 < u₀) (hL₀ : u₀ ≤ L) :
    (Nat.ceil (L / u₀) : ℝ) * Real.sqrt u₀ ≤ 2 * Real.sqrt L * Real.sqrt (L / u₀) := by
  have hL : 0 < L := hu₀.trans_le hL₀
  have hq : 1 ≤ L / u₀ := (one_le_div hu₀).mpr hL₀
  have hceil : (Nat.ceil (L / u₀) : ℝ) ≤ 2 * (L / u₀) := by
    have h := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ L / u₀)
    linarith
  have hsqrtdiv : Real.sqrt (L / u₀) = Real.sqrt L / Real.sqrt u₀ :=
    Real.sqrt_div hL.le u₀
  have hsu : 0 < Real.sqrt u₀ := Real.sqrt_pos.mpr hu₀
  have hne : Real.sqrt u₀ ≠ 0 := hsu.ne'
  have hsq : Real.sqrt u₀ * Real.sqrt u₀ = u₀ := Real.mul_self_sqrt hu₀.le
  calc (Nat.ceil (L / u₀) : ℝ) * Real.sqrt u₀
      ≤ 2 * (L / u₀) * Real.sqrt u₀ := by gcongr
    _ = 2 * L / Real.sqrt u₀ := by
        field_simp
        rw [sq, hsq]
    _ = 2 * (Real.sqrt L * Real.sqrt L) / Real.sqrt u₀ := by rw [Real.mul_self_sqrt hL.le]
    _ = 2 * Real.sqrt L * (Real.sqrt L / Real.sqrt u₀) := by ring
    _ = 2 * Real.sqrt L * Real.sqrt (L / u₀) := by rw [hsqrtdiv]

/-- The same bound with `cellCount = ⌈L/u₀⌉+1`, and with `L ≤ B`. -/
theorem cellCount_mul_sqrt_le {u₀ L B : ℝ} (hu₀ : 0 < u₀) (hL₀ : u₀ ≤ L) (hLB : L ≤ B) :
    (cellCount u₀ L : ℝ) * Real.sqrt u₀ ≤ 3 * Real.sqrt B * Real.sqrt (L / u₀) := by
  have hL : 0 < L := hu₀.trans_le hL₀
  have hB : 0 < B := hL.trans_le hLB
  have hq : 1 ≤ L / u₀ := (one_le_div hu₀).mpr hL₀
  have hc : (cellCount u₀ L : ℝ) ≤ 3 * (L / u₀) := by
    have h1 := cellCount_le hu₀ hL.le
    linarith
  have hsqrtdiv : Real.sqrt (L / u₀) = Real.sqrt L / Real.sqrt u₀ :=
    Real.sqrt_div hL.le u₀
  have hsu : 0 < Real.sqrt u₀ := Real.sqrt_pos.mpr hu₀
  have hne : Real.sqrt u₀ ≠ 0 := hsu.ne'
  have hsq : Real.sqrt u₀ * Real.sqrt u₀ = u₀ := Real.mul_self_sqrt hu₀.le
  have hsqrtB : Real.sqrt L ≤ Real.sqrt B := Real.sqrt_le_sqrt hLB
  calc (cellCount u₀ L : ℝ) * Real.sqrt u₀
      ≤ 3 * (L / u₀) * Real.sqrt u₀ := by gcongr
    _ = 3 * L / Real.sqrt u₀ := by
        field_simp
        rw [sq, hsq]
    _ = 3 * (Real.sqrt L * Real.sqrt L) / Real.sqrt u₀ := by rw [Real.mul_self_sqrt hL.le]
    _ = 3 * Real.sqrt L * (Real.sqrt L / Real.sqrt u₀) := by ring
    _ ≤ 3 * Real.sqrt B * Real.sqrt (L / u₀) := by rw [hsqrtdiv]; gcongr

/-- The crude distant-time integral estimate is genuinely insufficient:
`s² a³ ≤ s a⁴` fails whenever `0 < a < s`. -/
theorem crude_bound_insufficient {s a : ℝ} (hs : 0 < s) (ha : 0 < a) (h : a < s) :
    ¬ (s ^ 2 * a ^ 3 ≤ s * a ^ 4) := by
  intro hle
  have hpos : 0 < s * a ^ 3 := by positivity
  have h2 : s * a ^ 3 * s ≤ s * a ^ 3 * a := by nlinarith [hle]
  nlinarith

end RieszChaos.ProofsB
