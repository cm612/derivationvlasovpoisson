module
public import RepulsiveChaos.Infra.Convex
public import RepulsiveChaos.Stress.Setting

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- (GM2) Points with the same unit-cube index are within `√3`. -/
theorem cube_diam {x y : Pos} (h : cubeIndex 1 0 x = cubeIndex 1 0 y) : ‖x - y‖ ≤ Real.sqrt 3 := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  have hc : ∀ i : Fin 3, (x i - y i) ^ 2 ≤ 1 := by
    intro i
    have hi := congrFun h i
    have hfl : ⌊x i⌋ = ⌊y i⌋ := by simpa [cubeIndex] using hi
    have hab : |x i - y i| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
    have hsq : (x i - y i) ^ 2 = |x i - y i| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (x i - y i)]
  calc ∑ i, ‖(x - y) i‖ ^ 2 = ∑ i : Fin 3, (x i - y i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _i : Fin 3, (1:ℝ) := Finset.sum_le_sum fun i _ => hc i
    _ = 3 := by simp

/-- (GM3) Counting cubes: the cube indices of points within `C` of a fixed `x` number at most `(2 ⌈C⌉ + 3)^3`. -/
theorem cube_count (x : Pos) (C : ℝ) (hC : 0 ≤ C) :
    {k : Frame | ∃ y : Pos, cubeIndex 1 0 y = k ∧ ‖y - x‖ ≤ C}.ncard ≤ (2 * ⌈C⌉₊ + 3) ^ 3 := by
  set N : ℕ := ⌈C⌉₊ with hN
  have hCN : C ≤ (N : ℝ) := Nat.le_ceil C
  let box : Finset Frame := Fintype.piFinset (fun i : Fin 3 =>
    Finset.Icc (⌊x i⌋ - (N : ℤ)) (⌊x i⌋ + (N : ℤ)))
  have hsub : {k : Frame | ∃ y : Pos, cubeIndex 1 0 y = k ∧ ‖y - x‖ ≤ C} ⊆ (box : Set Frame) := by
    rintro k ⟨y, rfl, hy⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hyi : |(y - x) i| ≤ C := by
      have := PiLp.norm_apply_le (y - x) i
      rw [Real.norm_eq_abs] at this
      exact this.trans hy
    rw [PiLp.sub_apply, abs_le] at hyi
    simp only [cubeIndex, PiLp.zero_apply, sub_zero, div_one]
    constructor
    · have h1 : ⌊x i - (N : ℝ)⌋ ≤ ⌊y i⌋ := Int.floor_mono (by linarith [hyi.1])
      have h2 : ⌊x i - (N : ℝ)⌋ = ⌊x i⌋ - (N : ℤ) := by
        rw [Int.floor_sub_natCast]
      linarith
    · have h1 : ⌊y i⌋ ≤ ⌊x i + (N : ℝ)⌋ := Int.floor_mono (by linarith [hyi.2])
      have h2 : ⌊x i + (N : ℝ)⌋ = ⌊x i⌋ + (N : ℤ) := by
        rw [Int.floor_add_natCast]
      linarith
  have hcard : box.card = (2 * N + 1) ^ 3 := by
    simp only [box, Fintype.card_piFinset, Int.card_Icc, Fin.prod_univ_three]
    have : ∀ i : Fin 3, (⌊x i⌋ + (N : ℤ) + 1 - (⌊x i⌋ - (N : ℤ))).toNat = 2 * N + 1 := by
      intro i
      have : ⌊x i⌋ + (N : ℤ) + 1 - (⌊x i⌋ - (N : ℤ)) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
    simp only [this]
    ring
  calc {k : Frame | ∃ y : Pos, cubeIndex 1 0 y = k ∧ ‖y - x‖ ≤ C}.ncard
      ≤ (box : Set Frame).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet box)
    _ = box.card := Set.ncard_coe_finset box
    _ = (2 * N + 1) ^ 3 := hcard
    _ ≤ (2 * N + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3

/-- Two intervals with positive lengths whose open interiors are disjoint are ordered: one ends before the other begins. -/
theorem interval_order_of_disjoint {a b a' b' : ℝ} (hab : a < b) (hab' : a' < b')
    (hd : Disjoint (Ioo a b) (Ioo a' b')) : b ≤ a' ∨ b' ≤ a := by
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  rw [not_le] at h1 h2
  have hx : (max a a' + min b b') / 2 ∈ Ioo a b ∧ (max a a' + min b b') / 2 ∈ Ioo a' b' := by
    have hm : max a a' < min b b' := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨hab, h2⟩, ⟨h1, hab'⟩⟩
    constructor
    · constructor
      · linarith [le_max_left a a', min_le_left b b']
      · linarith [le_max_left a a', min_le_left b b']
    · constructor
      · linarith [le_max_right a a', min_le_right b b']
      · linarith [le_max_right a a', min_le_right b b']
  exact Set.disjoint_left.1 hd hx.1 hx.2

/-- (GM4) Three pairwise interior-disjoint intervals, each of length `≥ ℓ`, cannot all meet an interval of length `< ℓ`
(the middle one would be contained in it). -/
theorem three_intervals_impossible {ℓ : ℝ} (hℓ : 0 < ℓ) {c d : ℝ} (hcd : d - c < ℓ) (e : Fin 3 → ℝ × ℝ)
    (hlen : ∀ r, ℓ ≤ (e r).2 - (e r).1) (hmeet : ∀ r, ((Icc (e r).1 (e r).2) ∩ Icc c d).Nonempty)
    (hdisj : ∀ r r', r ≠ r' → Disjoint (Ioo (e r).1 (e r).2) (Ioo (e r').1 (e r').2)) : False := by
  have hpos : ∀ r, (e r).1 < (e r).2 := fun r => by linarith [hlen r]
  have hmeet' : ∀ r, c ≤ (e r).2 ∧ (e r).1 ≤ d := by
    intro r
    obtain ⟨x, hx1, hx2⟩ := hmeet r
    constructor
    · linarith [hx1.2, hx2.1]
    · linarith [hx1.1, hx2.2]
  have o01 := interval_order_of_disjoint (hpos 0) (hpos 1) (hdisj 0 1 (by decide))
  have o02 := interval_order_of_disjoint (hpos 0) (hpos 2) (hdisj 0 2 (by decide))
  have o12 := interval_order_of_disjoint (hpos 1) (hpos 2) (hdisj 1 2 (by decide))
  have l0 := hlen 0
  have l1 := hlen 1
  have l2 := hlen 2
  have m0 := hmeet' 0
  have m1 := hmeet' 1
  have m2 := hmeet' 2
  rcases o01 with h01 | h01 <;> rcases o02 with h02 | h02 <;> rcases o12 with h12 | h12 <;>
    linarith [hpos 0, hpos 1, hpos 2]

/-- Finite box of cube indices within `C` of a point (the box argument of `cube_count`, with the box as a finset). -/
theorem cube_ball_finset (x : Pos) (C : ℝ) (hC : 0 ≤ C) :
    ∃ F : Finset Frame, F.card ≤ (2 * ⌈C⌉₊ + 3) ^ 3 ∧
      ∀ k : Frame, (∃ y : Pos, cubeIndex 1 0 y = k ∧ ‖y - x‖ ≤ C) → k ∈ F := by
  set N : ℕ := ⌈C⌉₊ with hN
  have hCN : C ≤ (N : ℝ) := Nat.le_ceil C
  let box : Finset Frame := Fintype.piFinset (fun i : Fin 3 =>
    Finset.Icc (⌊x i⌋ - (N : ℤ)) (⌊x i⌋ + (N : ℤ)))
  refine ⟨box, ?_, ?_⟩
  · have hcard : box.card = (2 * N + 1) ^ 3 := by
      simp only [box, Fintype.card_piFinset, Int.card_Icc, Fin.prod_univ_three]
      have : ∀ i : Fin 3, (⌊x i⌋ + (N : ℤ) + 1 - (⌊x i⌋ - (N : ℤ))).toNat = 2 * N + 1 := by
        intro i
        have : ⌊x i⌋ + (N : ℤ) + 1 - (⌊x i⌋ - (N : ℤ)) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
      simp only [this]
      ring
    rw [hcard]
    exact Nat.pow_le_pow_left (by omega) 3
  · rintro k ⟨y, rfl, hy⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hyi : |(y - x) i| ≤ C := by
      have := PiLp.norm_apply_le (y - x) i
      rw [Real.norm_eq_abs] at this
      exact this.trans hy
    rw [PiLp.sub_apply, abs_le] at hyi
    simp only [cubeIndex, PiLp.zero_apply, sub_zero, div_one]
    constructor
    · have h1 : ⌊x i - (N : ℝ)⌋ ≤ ⌊y i⌋ := Int.floor_mono (by linarith [hyi.1])
      have h2 : ⌊x i - (N : ℝ)⌋ = ⌊x i⌋ - (N : ℤ) := by
        rw [Int.floor_sub_natCast]
      linarith
    · have h1 : ⌊y i⌋ ≤ ⌊x i + (N : ℝ)⌋ := Int.floor_mono (by linarith [hyi.2])
      have h2 : ⌊x i + (N : ℝ)⌋ = ⌊x i⌋ + (N : ℤ) := by
        rw [Int.floor_add_natCast]
      linarith

end RepulsiveChaos
