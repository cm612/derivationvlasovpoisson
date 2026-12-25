module

public import RieszChaos.ProofsB.RadialMoment

/-! # Passing the affinity bound from the time grid to the interval -/

@[expose] public section

namespace RieszChaos.ProofsB

/-- The square-root modulus on a sufficiently fine time grid controls the full interval. -/
theorem varSup_interpolate {T C u : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u) (N : ℕ)
    (g : Finset ℝ) (hg : ∀ s ∈ g, s ∈ Set.Icc (T/2) T)
    (hclose : ∀ t ∈ Set.Icc (T/2) T, ∃ s ∈ g, (N : ℝ)*|t-s| ≤ Real.exp (-8*u))
    (A E : ℝ → ℝ)
    (hmod : ∀ t ∈ Set.Icc (T/2) T, ∀ s ∈ Set.Icc (T/2) T,
      |A t-A s| ≤ C * Real.sqrt (N * |t-s|))
    (hgood : ∀ s ∈ g, A s ≤ Real.exp (-3*u))
    (he : ∀ t ∈ Set.Icc (T/2) T, E t ≤ Real.exp (u/2) * A t) :
    (⨆ t : Set.Icc (T/2) T, E t.1) ≤ (1+C)*Real.exp (-u) := by
  classical
  by_cases hn : Nonempty (Set.Icc (T/2) T)
  swap
  · let : IsEmpty (Set.Icc (T/2) T) := not_nonempty_iff.mp hn
    rw [Real.iSup_of_isEmpty]
    positivity
  let := hn
  refine ciSup_le fun t => ?_
  obtain ⟨s, hs, hdist⟩ := hclose t.1 t.2
  have hroot : Real.sqrt (Real.exp (-8*u)) = Real.exp (-4*u) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  have hA : A t.1 ≤ Real.exp (-3*u) + C * Real.exp (-4*u) := by
    have hm := (hmod t.1 t.2 s (hg s hs)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdist) hC)
    rw [hroot] at hm
    linarith [le_abs_self (A t.1 - A s), hgood s hs]
  calc
    E t.1 ≤ Real.exp (u/2) * A t.1 := he t.1 t.2
    _ ≤ Real.exp (u/2) * (Real.exp (-3*u) + C * Real.exp (-4*u)) :=
      mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le
    _ = Real.exp (u/2-3*u) + C * Real.exp (u/2-4*u) := by
      rw [mul_add, mul_left_comm (Real.exp (u/2)) C, ← Real.exp_add, ← Real.exp_add]
      simp only [sub_eq_add_neg, neg_mul]
    _ ≤ (1+C)*Real.exp (-u) := by
      rw [add_mul, one_mul]
      refine add_le_add (Real.exp_le_exp.mpr ?_) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
      all_goals linarith

end RieszChaos.ProofsB
