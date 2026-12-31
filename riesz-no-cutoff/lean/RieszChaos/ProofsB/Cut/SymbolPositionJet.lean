module

public import RieszChaos.ProofsB.M3.ComposeJets

@[expose] public section
namespace RieszChaos.ProofsB

/-- A positive velocity jet of a smooth observable of the position gains a factor
of elapsed time. Subtracting its value at the base point removes the order zero
term before applying the rescaled composition inequality. -/
theorem cut_symbol_position_jet {n : ℕ} {X : Pos → Pos} {G : Pos → ℝ}
    (hX : ContDiff ℝ n X) (hG : ContDiff ℝ n G) (v : Pos)
    {C B u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hB : 0 ≤ B)
    (hx : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j X v‖ ≤ C*u)
    (hg : ∀ j ≤ n, ‖iteratedFDeriv ℝ j G (X v)‖ ≤ B) :
    ∀ k, 1 ≤ k → k ≤ n →
      ‖iteratedFDeriv ℝ k (G ∘ X) v‖ ≤ (n.factorial : ℝ) * (max 1 C)^n * (B*u) := by
  let g := fun x => G x - G (X v)
  have hc : ContDiff ℝ n g := hG.sub contDiff_const
  have hb (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j g (X v)‖ ≤ B*u * u^(-(j : ℝ)) := by
    by_cases hj0 : j = 0
    · subst j
      simp [norm_iteratedFDeriv_zero, g, mul_nonneg hB hu.le]
    have hj1 : 1 ≤ j := by omega
    unfold g
    rw [iteratedFDeriv_sub_const_apply hj1, Real.rpow_neg hu.le, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos hu _)]
    exact mul_le_mul (hg j hj) (pow_le_of_le_one hu.le hu1 (by omega : j ≠ 0))
      (pow_nonneg hu.le _) hB
  intro k hk hkn
  have he := mthree_norm_comp_jets hX hc v (C := C) hu (L := 1) zero_le_one
    (fun j hp h => by simpa using hx j hp h) hb k hkn
  change ‖iteratedFDeriv ℝ k (fun x => (G ∘ X) x - G (X v)) v‖ ≤ _ at he
  simpa only [iteratedFDeriv_sub_const_apply hk, one_pow, mul_one] using he

end RieszChaos.ProofsB
