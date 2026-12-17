module

public import CoulombCutoff.Long.S5Paths.Connectivity

/-!
# rev3 §5.2: the group-level impulse argument (node B.5.4)

Realises L1611-1670 (the deterministic part).  Intervals of length `Δ`, `η_a = C_* 2^a η`; groups
formed by connecting initial marks within `200 L_T η_a`; at a contact `|X_i - X_j| ≤ b` between
groups the relative speed `w_*` is at least `100 η_a`; if `A` is the maximal variation of the
relative velocity from its contact value, comparison with the characteristics gives
`A ≤ 4η_a + ‖∇E‖_∞ Δ (b + 2η_a + Δ(w_* + A))`, whence `A ≤ w_*/4` for `Δ` small; projection
bounds the time within distance `l` by `C l/w_*`; the absolute impulse on a shell of radius
`l ≥ ε` is at most `C/(N l w_*)`, the total at most `C η²/w_*`; faster contacts cost `O(η²/N)`;
on `[0,T]` an extra factor `O(1 + T/Δ)`.

Lean form: two deterministic lemmas.  `contact_speed_stable`: for every `Λ ≥ 0` there is `Δ₀ > 0`
such that for `0 < Δ ≤ Δ₀`, `0 < η_a`, `0 ≤ b ≤ η_a`, `w ≥ 100 η_a` and `0 ≤ A` with
`A ≤ 4η_a + Λ Δ (b + 2η_a + Δ(w + A))` one has `A ≤ w/4` (`Λ = ‖∇E‖_∞`; the paper's "`b ≪ η_a`"
is `b ≤ η_a`).  `impulse_of_speed`: if `R` is differentiable on `J = [t_0, t_1]` with
`⟨Ṙ, e⟩ ≥ w/2` for a unit vector `e`, then `∫_J (C/N)(ε + |R|)⁻² ≤ C'/(N ε w)` (`= C' η²/w`
for `η² = 1/(Nε)`), `C'` depending only on `C`.  The group-formation and bookkeeping steps
(components of size `≤ m_D` and diameter `O(η_a)`, `L_T`) are covered by B.5.3 and are not
restated.
Differs from the paper: the projection lemma is stated with the sharp hypothesis `⟨Ṙ, e⟩ ≥ w/2`
instead of "`A ≤ w_*/4`" (equivalent for `e = Ṙ(contact)/w_*`).

Main declarations: `contact_speed_stable`, `impulse_of_speed`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `A ≤ w/4` for small `Δ` (rev3 L1627-1634; B.5.4). -/
theorem contact_speed_stable (Λ : ℝ) (hΛ : 0 ≤ Λ) : ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
    ∀ Δ ηa b w A : ℝ, 0 < Δ → Δ ≤ Δ₀ → 0 < ηa → 0 ≤ b → b ≤ ηa → 100 * ηa ≤ w → 0 ≤ A →
      A ≤ 4 * ηa + Λ * Δ * (b + 2 * ηa + Δ * (w + A)) → A ≤ w / 4 := by
  sorry

/-- **Impulse of a sustained approach** (rev3 L1634-1641; B.5.4): the absolute impulse of a force
of size `C (ε + |R|)⁻² / N` along a path moving at speed `≥ w/2` in a fixed direction is at most
`C'/(N ε w)`. -/
theorem impulse_of_speed (C : ℝ) : ∃ C' : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ ε w : ℝ, 0 < ε → 0 < w →
    ∀ R R' : ℝ → Pos, ∀ e : Pos, ‖e‖ = 1 → ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ →
      (∀ s ∈ Set.Icc t₀ t₁, HasDerivAt R (R' s) s) →
      (∀ s ∈ Set.Icc t₀ t₁, w / 2 ≤ inner ℝ (R' s) e) →
        ∫ s in t₀..t₁, C / N * (ε + ‖R s‖) ^ (-(2 : ℝ)) ≤ C' / (N * ε * w) := by
  sorry

end CoulombCutoff
