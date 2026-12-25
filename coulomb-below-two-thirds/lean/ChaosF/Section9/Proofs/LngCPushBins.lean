module

public import ChaosF.Section9.LongDefs

/-! A fixed finite set of upper approximations to the push speed exponent. -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set Classical

/-- Round `xVp` upwards on a grid of mesh `1/1000` independent of the level and `N`. -/
theorem lngC_push_bins : ∃ B : Finset ℝ,
    (∀ b ∈ B, -(73 / 1000 : ℝ) ≤ b ∧ b ≤ 0) ∧
    ∀ x ∈ Icc xe xD, ∃ b ∈ B, xVp x ≤ b ∧ b ≤ xVp x + 1 / 1000 := by
  let grid (i : ℕ) : ℝ := (i : ℝ) / 1000 - 73 / 1000
  refine ⟨(Finset.range 25).image grid, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hb
    have hnat : i < 25 := Finset.mem_range.1 hi
    have hri : (i : ℝ) < 25 := by exact_mod_cast hnat
    have hri₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    dsimp only [grid]
    constructor <;> linarith
  · intro x hx
    have hxp : -(73 / 1000 : ℝ) ≤ xVp x ∧ xVp x ≤ -(50 / 1000 : ℝ) := by
      obtain ⟨h₁, h₂⟩ := hx
      unfold xVp lev xD xe eta at *
      norm_num at *
      constructor <;> linarith
    let y := 1000 * xVp x + 73
    have hy₀ : 0 ≤ y := by dsimp [y]; linarith [hxp.1]
    have hy₂₃ : y ≤ 23 := by dsimp [y]; linarith [hxp.2]
    let i := ⌈y⌉₊
    have hi : i ≤ 23 := Nat.ceil_le.2 (by exact_mod_cast hy₂₃)
    have hlo : y ≤ (i : ℝ) := Nat.le_ceil y
    have hhi : (i : ℝ) < y + 1 := Nat.ceil_lt_add_one hy₀
    refine ⟨grid i, Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩, ?_, ?_⟩
    · dsimp only [grid, y] at hlo ⊢
      linarith
    · dsimp only [grid, y] at hhi ⊢
      linarith

end ChaosF.Proofs
