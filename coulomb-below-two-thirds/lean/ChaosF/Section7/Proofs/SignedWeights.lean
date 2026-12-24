module

public import ChaosF.Section7.SignedDefs
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace ChaosF.S7

open S6

private theorem signed_Bw_nonneg {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N)
    (J : Set ℝ) (i k : Fin N) : 0 ≤ F.Bw s Z J i k := by
  unfold Pred.Bw
  apply mul_nonneg
  · simp only [charge,scTau,powScale]
    positivity
  · apply MeasureTheory.integral_nonneg
    intro t
    simp only [scRf,powScale]
    positivity

theorem signed_bpair_nonneg {N n : ℕ} (F : Pred) (s : ℝ) (Z : Config N)
    (M : Fin n → Fin N × Fin N) (e d : Fin n) : 0 ≤ bpair F s Z M e d := by
  unfold bpair
  exact Finset.sum_nonneg fun k _ =>
    add_nonneg (le_min zero_le_one (signed_Bw_nonneg _ _ _ _ _ _))
      (le_min zero_le_one (signed_Bw_nonneg _ _ _ _ _ _))

private theorem signed_HW_nonneg {N : ℕ} (F : Pred) (L : Restart N)
    (Z : Config N) (i k : Fin N) : 0 ≤ Hw F L Z i k :=
  le_min zero_le_one (signed_Bw_nonneg _ _ _ _ _ _)

private theorem signed_contribution_nonneg {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ → ℝ) (Z : Config N) (i k : Fin N) :
    0 ≤ Hw F L Z i k * (‖Jhat F L χ Z i‖ + ‖Jhat F L χ Z k‖) :=
  mul_nonneg (signed_HW_nonneg _ _ _ _ _) (by positivity)

theorem signed_dpair_nonneg {N n : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ → ℝ) (Z : Config N) (M : Fin n → Fin N × Fin N) (e : Fin n) :
    0 ≤ dpair F L χ Z M e := by
  have h (i j : Fin N) : 0 ≤ dprime F L χ Z i j := by
    unfold dprime
    exact mul_nonneg (by simp only [scTau,powScale]; positivity)
      (Finset.sum_nonneg fun k _ => signed_contribution_nonneg _ _ _ _ _ _)
  exact add_nonneg (h _ _) (h _ _)

/-- Off-diagonal price contributions are nonnegative, and remove only the
two corresponding endpoints from the full displacement price. -/
theorem signed_cpair_bounds {N n : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ → ℝ) (Z : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) {e d : Fin n} (hed : e ≠ d) :
    0 ≤ cpair F L χ Z M e d ∧ cpair F L χ Z M e d ≤ dpair F L χ Z M e := by
  let a (i k : Fin N) := Hw F L Z i k * (‖Jhat F L χ Z i‖ + ‖Jhat F L χ Z k‖)
  let I : Finset (Fin N) := {(M d).1,(M d).2}
  have hτ : 0 ≤ scTau N := by simp only [scTau,powScale]; positivity
  have hsub (i j : Fin N) (hi : i = (M e).1 ∨ i = (M e).2)
      (hj : j = (M e).1 ∨ j = (M e).2) :
      I ⊆ (Finset.univ.erase i).erase j := by
    have hne (k : Fin N) (hk : k ∈ I) (b : Fin N)
        (hb : b = (M e).1 ∨ b = (M e).2) : k ≠ b := by
      intro h
      have hk' : k = (M d).1 ∨ k = (M d).2 := by simpa [I] using hk
      rcases hk' with rfl|rfl <;> rcases hb with rfl|rfl
      · exact hed (Sum.inl.inj (hM (show (M d).1 = (M e).1 from h))).symm
      · have h' : (Sum.inl d : Fin n ⊕ Fin n) = Sum.inr e := hM h
        cases h'
      · have h' : (Sum.inr d : Fin n ⊕ Fin n) = Sum.inl e := hM h
        cases h'
      · exact hed (Sum.inr.inj (hM (show (M d).2 = (M e).2 from h))).symm
    intro k hk
    exact Finset.mem_erase.mpr ⟨hne _ hk _ hj,Finset.mem_erase.mpr ⟨hne _ hk _ hi,Finset.mem_univ _⟩⟩
  change 0 ≤ scTau N*(∑ k ∈ I, (a (M e).1 k + a (M e).2 k)) ∧ _
  constructor
  · exact mul_nonneg hτ (Finset.sum_nonneg fun k _ => add_nonneg
      (signed_contribution_nonneg _ _ _ _ _ _) (signed_contribution_nonneg _ _ _ _ _ _))
  · change scTau N*(∑ k ∈ I, (a (M e).1 k + a (M e).2 k)) ≤
      scTau N*(∑ k ∈ (Finset.univ.erase (M e).1).erase (M e).2, a (M e).1 k) +
      scTau N*(∑ k ∈ (Finset.univ.erase (M e).2).erase (M e).1, a (M e).2 k)
    rw [Finset.sum_add_distrib,mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (hsub _ _ (Or.inl rfl) (Or.inr rfl)) (fun k _ _ => signed_contribution_nonneg _ _ _ _ _ _)) hτ)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (hsub _ _ (Or.inr rfl) (Or.inl rfl)) (fun k _ _ => signed_contribution_nonneg _ _ _ _ _ _)) hτ)

end ChaosF.S7
