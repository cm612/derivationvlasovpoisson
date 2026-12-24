module
public import Mathlib.Tactic

@[expose] public section
namespace RepulsiveChaos
open Set

/-- (FC2) Abstract chain: with `h ≥ h₀ > 0` and `a < b` the iteration `t_{k+1} = min b (t_k + h(t_k)/64)` from `a` reaches `b`
after finitely many steps, strictly increasing until then, with `m ≥ 2`. -/
theorem chain_exists (a b h₀ : ℝ) (h : ℝ → ℝ) (hab : a < b) (h0 : 0 < h₀) (hh : ∀ t, h₀ ≤ h t) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ t : ℕ → ℝ, t 0 = a ∧ t (m - 1) = b ∧
      ∀ r, r + 1 < m → t (r + 1) = min b (t r + h (t r) / 64) ∧ t r < t (r + 1) := by
  obtain ⟨f, hf0, hfs⟩ : ∃ f : ℕ → ℝ, f 0 = a ∧ ∀ k, f (k + 1) = min b (f k + h (f k) / 64) :=
    ⟨fun k => Nat.rec (motive := fun _ => ℝ) a (fun _ x => min b (x + h x / 64)) k, rfl,
      fun k => rfl⟩
  have hδ : 0 < h₀ / 64 := div_pos h0 (by norm_num)
  have hle : ∀ k, f k ≤ b := by
    intro k
    induction k with
    | zero => rw [hf0]; exact hab.le
    | succ k _ => rw [hfs]; exact min_le_left _ _
  have hlow : ∀ k : ℕ, min b (a + k * (h₀ / 64)) ≤ f k := by
    intro k
    induction k with
    | zero => rw [hf0]; simp [hab.le]
    | succ k ih =>
      rw [hfs]
      have hk := hh (f k)
      have key : min b (a + ((k + 1 : ℕ) : ℝ) * (h₀ / 64)) ≤ min b (a + k * (h₀ / 64)) + h₀ / 64 := by
        rcases le_total (a + k * (h₀ / 64)) b with h1 | h1
        · rw [min_eq_right h1]
          have e : a + ((k + 1 : ℕ) : ℝ) * (h₀ / 64) = a + k * (h₀ / 64) + h₀ / 64 := by
            push_cast; ring
          rw [e]
          exact min_le_right _ _
        · rw [min_eq_left h1]
          exact (min_le_left _ _).trans (by linarith)
      apply le_min
      · exact min_le_left _ _
      · have h2 : min b (a + ((k + 1 : ℕ) : ℝ) * (h₀ / 64)) ≤ f k + h (f k) / 64 :=
          key.trans (by linarith [ih, hk])
        exact h2
  have hex : ∃ k, f k = b := by
    obtain ⟨k0, hk0⟩ := exists_nat_gt ((b - a) / (h₀ / 64))
    refine ⟨k0, ?_⟩
    have h1 : b ≤ a + k0 * (h₀ / 64) := by
      have := (div_lt_iff₀ hδ).1 hk0
      linarith
    have := hlow k0
    rw [min_eq_left h1] at this
    exact le_antisymm (hle k0) this
  classical
  obtain ⟨K, hK, hmin⟩ : ∃ K, f K = b ∧ ∀ r < K, f r ≠ b :=
    ⟨Nat.find hex, Nat.find_spec hex, fun r hr => Nat.find_min hex hr⟩
  have hK0 : K ≠ 0 := by
    intro h0'
    have := hK
    rw [h0', hf0] at this
    linarith
  refine ⟨K + 1, by omega, f, hf0, by simpa using hK, ?_⟩
  intro r hr
  have hrb : f r < b := lt_of_le_of_ne (hle r) (hmin r (by omega))
  refine ⟨hfs r, ?_⟩
  rw [hfs r]
  have hpos : 0 < h (f r) / 64 := by
    have := hh (f r)
    exact div_pos (by linarith) (by norm_num)
  exact lt_min hrb (by linarith)

/-- Consecutive strict increase along an index range gives strict increase on the range. -/
theorem strict_of_succ (m : ℕ) (t : ℕ → ℝ) (h : ∀ r, r + 1 < m → t r < t (r + 1)) :
    ∀ r r', r < r' → r' < m → t r < t r' := by
  intro r r' hlt hr'
  induction r' with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | heq
    · have h1 := ih hlt' (by omega)
      have h2 := h k (by omega)
      linarith
    · subst heq
      exact h r (by omega)

end RepulsiveChaos
