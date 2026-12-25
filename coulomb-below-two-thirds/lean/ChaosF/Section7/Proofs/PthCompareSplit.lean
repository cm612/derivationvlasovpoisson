module

public import ChaosF.Setting.Scales

@[expose] public section

namespace ChaosF.Proofs
open Set Classical

/-- Split the difference into separate losses of the multipliers and the difference of the works. -/
theorem pth_compare_split (m r w : Bool → ℝ) (hm : ∀ b, m b ∈ Icc (0 : ℝ) 1)
    (hr : ∀ b, r b ∈ Icc (0 : ℝ) 1) :
    |m false*r false*w false - m true*r true*w true| ≤
      (∑ b : Bool, m b * (r b - min (r false) (r true)) * |w b|) +
      (∑ b : Bool, (m b - min (m false) (m true)) * min (r false) (r true) * |w b|) +
      (if (∀ b, 0 < m b ∧ 0 < r b) then |w false - w true| else 0) := by
  let m₀ := min (m false) (m true)
  let r₀ := min (r false) (r true)
  let A (b : Bool) := m b * (r b - r₀)
  let B (b : Bool) := (m b - m₀) * r₀
  have hm₀ : 0 ≤ m₀ := le_min (hm false).1 (hm true).1
  have hr₀ : 0 ≤ r₀ := le_min (hr false).1 (hr true).1
  have hmin (f : Bool → ℝ) (b : Bool) : min (f false) (f true) ≤ f b := by
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hA (b : Bool) : 0 ≤ A b := mul_nonneg (hm b).1 (sub_nonneg.mpr (hmin r b))
  have hB (b : Bool) : 0 ≤ B b := mul_nonneg (sub_nonneg.mpr (hmin m b)) hr₀
  have hsplit (f : Bool → ℝ) (hf : ∀ b, 0 ≤ f b) :
      |f false * w false - f true * w true| ≤ ∑ b : Bool, f b * |w b| := by
    rw [Fintype.sum_bool, add_comm]
    simpa [sub_eq_add_neg, abs_mul, abs_of_nonneg (hf false),
      abs_of_nonneg (hf true)] using abs_add_le (f false * w false) (-(f true * w true))
  have hcommon : |m₀ * r₀ * (w false - w true)| ≤
      (if (∀ b, 0 < m b ∧ 0 < r b) then |w false - w true| else 0) := by
    split_ifs with h
    · rw [abs_mul, abs_of_nonneg (mul_nonneg hm₀ hr₀)]
      have hm₁ : m₀ ≤ 1 := (hmin m false).trans (hm false).2
      have hr₁ : r₀ ≤ 1 := (hmin r false).trans (hr false).2
      have hprod : m₀ * r₀ ≤ 1 := by
        calc
          _ ≤ 1 * r₀ := mul_le_mul_of_nonneg_right hm₁ hr₀
          _ = r₀ := one_mul _
          _ ≤ 1 := hr₁
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod (abs_nonneg (w false - w true))
    · have hzero : m₀ = 0 ∨ r₀ = 0 := by
        by_contra! hn
        exact h fun b => ⟨(lt_of_le_of_ne hm₀ (Ne.symm hn.1)).trans_le (hmin m b),
          (lt_of_le_of_ne hr₀ (Ne.symm hn.2)).trans_le (hmin r b)⟩
      rcases hzero with hzero | hzero <;> simp [hzero]
  rw [show m false*r false*w false - m true*r true*w true =
      ((A false * w false - A true * w true) + (B false * w false - B true * w true)) +
        m₀ * r₀ * (w false - w true) by
      dsimp [A, B]
      ring]
  exact (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (hsplit A hA) (hsplit B hB))) hcommon)

end ChaosF.Proofs
