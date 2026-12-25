module

public import ChaosF.Section6.Proofs.PairCapFast
public import ChaosF.Section7.Proofs.PthWorkScales

/-! # Job MKt, lemma F3: the relative velocity along a step is almost constant

On the whole window `[α, θ]` the relative velocity of two labels moves by at most `2 Cf τ`
(`cap_rel_vel_bound`), and `2 Cf τ ≤ b_f/32` on the fine work scale (`pth_work_scales`, since `τ ≪ b_f`).
Hence the launch relative velocity controls the relative velocity at every time of the window up to
`b_f/16`, which is the velocity bookkeeping used by the classes of the clause `fourth`.
-/

@[expose] public section

namespace ChaosF.Proofs

open S6 Set

/-- The relative velocity of two labels, at any time of `[α, θ]`, differs from its launch value by at most
`b_f/16` on the fine work scale. -/
theorem mkt_vel_launch (Cf : ℝ) : ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad cf s : ℝ) (w₀ w₁ : Phase) (t : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
    t ∈ Icc F.α F.θ →
    ‖(F.E.φ t s w₀ - F.E.φ t s w₁).2 - (F.E.φ F.α s w₀ - F.E.φ F.α s w₁).2‖ ≤ scBf N / 16 := by
  obtain ⟨N₂, hs⟩ := pth_work_scales Cf
  refine ⟨N₂ + 2, ?_⟩
  intro F N P Bs T pad cf s w₀ w₁ t hN h ht
  have hN2 : N₂ ≤ N := by omega
  have hsc := (hs N hN2 (by omega)).1
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : 0 < (N : ℝ) := zero_lt_one.trans_le hn₁
  have hR : 0 ≤ scRf N / scTau N := by
    apply div_nonneg
    · exact (Real.rpow_pos_of_pos hn _).le
    · exact (Real.rpow_pos_of_pos hn _).le
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨1, by omega⟩
  let Z : Config N := fun k => if k = i then w₀ else w₁
  have hji : j ≠ i := fun he => Nat.one_ne_zero (congrArg Fin.val he)
  have hb := cap_rel_vel_bound (F := F) s Z P Bs T pad Cf cf h i j t ht
  simp only [Pred.rel, Pred.path, Z, ite_eq_left rfl, ite_eq_right hji] at hb
  have hB : 0 ≤ scBf N := (Real.rpow_pos_of_pos hn _).le
  have hτ : 2 * Cf * scTau N ≤ scBf N / 32 := by linarith
  linarith

end ChaosF.Proofs
