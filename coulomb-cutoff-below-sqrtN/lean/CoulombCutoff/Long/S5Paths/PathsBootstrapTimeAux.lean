module

public import CoulombCutoff.Long.S2Law.DeductionAux3

@[expose] public section

namespace CoulombCutoff

/-- A strict improvement at the end of any prefix prevents a first hitting time. -/
theorem pathsBootstrap_prefix {g : ℝ → ℝ} {a b c : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (ha : g a < c)
    (hstep : ∀ t ∈ Set.Icc a b, (∀ s ∈ Set.Icc a t, g s ≤ c) → g t < c) :
    ∀ t ∈ Set.Icc a b, g t < c := by
  intro t ht
  by_contra hn
  obtain ⟨u, hu, heq, hbefore⟩ := exists_first_hit hg ha ⟨t, ht, le_of_not_gt hn⟩
  have hh : ∀ s ∈ Set.Icc a u, g s ≤ c := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hl | rfl
    · exact (hbefore s ⟨hs.1, hl⟩).le
    · exact heq.le
  exact (hstep u hu hh).ne heq

/-- Scalar bootstrap on clipped time windows, with a threshold doubling from one
window to the next. The premise is a *local* prefix improvement, not an a priori
bound at the final threshold. -/
theorem pathsBootstrap_doubling {g : ℝ → ℝ} {ts T Δ A : ℝ} (hΔ : 0 < Δ)
    (hA : 0 < A) (hts : ts ∈ Set.Icc (0 : ℝ) T)
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) ts)) (hinit : g 0 ≤ A / 2)
    (hstep : ∀ k : ℕ, let lo := min ((k : ℝ) * Δ) ts
      let hi := min (((k : ℝ) + 1) * Δ) ts
      let η := A * (2 : ℝ)^k
      g lo ≤ η / 2 → ∀ t ∈ Set.Icc lo hi,
        (∀ s ∈ Set.Icc lo t, g s ≤ η) → g t < η) :
    g ts ≤ A * (2 : ℝ)^⌈T / Δ⌉₊ / 2 := by
  let a (k : ℕ) := min ((k : ℝ) * Δ) ts
  let η (k : ℕ) := A * (2 : ℝ)^k
  have hη (k : ℕ) : 0 < η k := by dsimp [η]; positivity
  have hmono (k : ℕ) : a k ≤ a (k + 1) := by
    dsimp [a]
    push_cast
    exact min_le_min_right _ (mul_le_mul_of_nonneg_right (by linarith) hΔ.le)
  have haa (k : ℕ) : a k ∈ Set.Icc (0 : ℝ) ts := by
    exact ⟨le_min (by positivity) hts.1, min_le_right _ _⟩
  have hbase (k : ℕ) : g (a k) ≤ η k / 2 := by
    induction k with
    | zero => simpa [a, η, min_eq_left hts.1] using hinit
    | succ k ih =>
      have hηstep : η (k + 1) / 2 = η k := by dsimp [η]; rw [pow_succ]; ring
      rw [hηstep]
      apply le_of_lt (pathsBootstrap_prefix
        (hg.mono (Set.Icc_subset_Icc (haa k).1 (haa (k + 1)).2))
        (ih.trans_lt (by linarith [hη k])) ?_ _ ⟨hmono k, le_rfl⟩)
      simpa only [a, η, Nat.cast_add, Nat.cast_one] using hstep k ih
  have hl : ts ≤ (⌈T / Δ⌉₊ : ℝ) * Δ := by
    exact hts.2.trans ((div_le_iff₀ hΔ).mp (Nat.le_ceil _))
  have hl' : a ⌈T / Δ⌉₊ = ts := min_eq_right hl
  have hh := hbase ⌈T / Δ⌉₊
  rwa [hl'] at hh

end CoulombCutoff
