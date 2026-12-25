module

public import ChaosF.Section9.LongDefs

/-! # A fixed grid of upper approximations to the moderate speed exponent -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set Classical

theorem lngC_mod_bins : ∃ B : Finset ℝ,
    (∀ b ∈ B, -(1 / 10 : ℝ) ≤ b ∧ b ≤ 0) ∧
    ∀ x ∈ Icc xe xD, ∃ b ∈ B, xVs x ≤ b ∧ b ≤ xVs x + 1 / 100000 := by
  let grid (i : ℕ) : ℝ := (i : ℝ) / 100000 - 1 / 10
  refine ⟨(Finset.range 10001).image grid, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    have hi' : i ≤ 10000 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hri : (i : ℝ) ≤ 10000 := by exact_mod_cast hi'
    have hri₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    dsimp only [grid]
    constructor <;> linarith
  · intro x hx
    have hxv : -(1 / 10 : ℝ) ≤ xVs x ∧ xVs x ≤ 0 := by
      obtain ⟨h₁, h₂⟩ := hx
      unfold xVs lev xD xe eta at *
      norm_num at *
      constructor <;> linarith
    let y := 100000 * xVs x + 10000
    have hy₀ : 0 ≤ y := by dsimp only [y]; linarith [hxv.1]
    have hy₁ : y ≤ 10000 := by dsimp only [y]; linarith [hxv.2]
    let i := ⌈y⌉₊
    have hi : i ≤ 10000 := Nat.ceil_le.mpr (by exact_mod_cast hy₁)
    have hlo : y ≤ (i : ℝ) := Nat.le_ceil y
    have hhi : (i : ℝ) < y + 1 := Nat.ceil_lt_add_one hy₀
    refine ⟨grid i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩, ?_, ?_⟩
    · dsimp only [grid, y] at hlo ⊢
      linarith
    · dsimp only [grid, y] at hhi ⊢
      linarith

end ChaosF.Proofs
