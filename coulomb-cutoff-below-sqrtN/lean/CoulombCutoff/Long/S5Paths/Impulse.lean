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
`⟨Ṙ, e⟩ ≥ w/2` for a unit vector `e`, then (with `C'` depending only on `C`, `η² = 1/(Nε)`) the
time within distance `l` is `≤ C' l/w`, the impulse `∫ (C/N)(ε + |R|)⁻²` on the shell
`l ≤ |R| ≤ 2l` (`l ≥ ε`) is `≤ C'/(N l w)`, on the ball `|R| ≤ ε` it is `≤ C'/(N ε w)`, the total is
`≤ C' η²/w`, `≤ C' η²/η_a` at a contact between groups (`w ≥ 100 η_a`, the low-speed clause) and
`≤ C' η²/N²` for `w ≥ N²`; `faster_contacts`: per particle the contacts at speeds `≥ N²` cost
`O(η²/N)`.  The group-formation and bookkeeping steps (components of size `≤ m_D` and diameter
`O(η_a)`, `L_T`, the factor `O(1 + T/Δ)`) are covered by B.5.3 and the proof of Proposition 6
(B.5.11) and are not restated.
Differs from the paper: the projection lemma is stated with the sharp hypothesis `⟨Ṙ, e⟩ ≥ w/2`
instead of "`A ≤ w_*/4`" (equivalent for `e = Ṙ(contact)/w_*`).

Main declarations: `contact_speed_stable`, `impulse_of_speed`, `faster_contacts`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `A ≤ w/4` for small `Δ` (rev3 L1627-1634; B.5.4). -/
theorem contact_speed_stable (Λ : ℝ) (hΛ : 0 ≤ Λ) : ∃ Δ₀ : ℝ, 0 < Δ₀ ∧
    ∀ Δ ηa b w A : ℝ, 0 < Δ → Δ ≤ Δ₀ → 0 < ηa → 0 ≤ b → b ≤ ηa → 100 * ηa ≤ w → 0 ≤ A →
      A ≤ 4 * ηa + Λ * Δ * (b + 2 * ηa + Δ * (w + A)) → A ≤ w / 4 := by
  sorry

/-- **Impulse of a sustained approach** (rev3 L1634-1641; B.5.4).  Let the relative position `R`
move on `I = [t_0, t_1]` with `⟨Ṙ, e⟩ ≥ w/2` for a unit vector `e` (the conclusion
`A ≤ w_*/4` of `contact_speed_stable`), and let the force be at most `C (ε + |R|)⁻²/N`.  Then, with
`C'` depending only on `C` and `η² = (Nε)⁻¹`:
1. the time spent within distance `l` is at most `C' l/w` ("projection bounds the time spent within
   distance `l` by `C l/w_*`");
2. the absolute impulse on the shell `l ≤ |R| ≤ 2l` of radius `l ≥ ε` is at most `C'/(N l w)`,
   and on the ball `|R| ≤ ε` at most `C'/(N ε w)` (the dyadic shells "including the ball at `ε`");
3. the total absolute impulse is at most `C' η²/w`;
4. (low speeds, L1656-1659) at a contact between groups, `w ≥ 100 η_a`, it is at most
   `C' η²/η_a`;
5. (faster contacts, L1638-1639) for `w ≥ N²` it is at most `C' η²/N²` (per particle `O(η²/N)`,
   `faster_contacts`). -/
theorem impulse_of_speed (C : ℝ) : ∃ C' : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ ε w : ℝ, 0 < ε → 0 < w →
    ∀ R R' : ℝ → Pos, ∀ e : Pos, ‖e‖ = 1 → ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ →
      (∀ s ∈ Set.Icc t₀ t₁, HasDerivAt R (R' s) s) →
      (∀ s ∈ Set.Icc t₀ t₁, w / 2 ≤ inner ℝ (R' s) e) →
        (∀ l : ℝ, 0 ≤ l →
          volume {s | s ∈ Set.Icc t₀ t₁ ∧ ‖R s‖ ≤ l} ≤ ENNReal.ofReal (C' * l / w)) ∧
        (∀ l : ℝ, ε ≤ l →
          ∫ s in t₀..t₁, Set.indicator {s | l ≤ ‖R s‖ ∧ ‖R s‖ ≤ 2 * l}
            (fun s => C / N * (ε + ‖R s‖) ^ (-(2 : ℝ))) s ≤ C' / (N * l * w)) ∧
        (∫ s in t₀..t₁, Set.indicator {s | ‖R s‖ ≤ ε}
            (fun s => C / N * (ε + ‖R s‖) ^ (-(2 : ℝ))) s ≤ C' / (N * ε * w)) ∧
        (∫ s in t₀..t₁, C / N * (ε + ‖R s‖) ^ (-(2 : ℝ)) ≤ C' * ((N : ℝ) * ε)⁻¹ / w) ∧
        (∀ ηa : ℝ, 0 < ηa → 100 * ηa ≤ w →
          ∫ s in t₀..t₁, C / N * (ε + ‖R s‖) ^ (-(2 : ℝ)) ≤ C' * ((N : ℝ) * ε)⁻¹ / ηa) ∧
        ((N : ℝ) ^ 2 ≤ w →
          ∫ s in t₀..t₁, C / N * (ε + ‖R s‖) ^ (-(2 : ℝ)) ≤ C' * ((N : ℝ) * ε)⁻¹ / (N : ℝ) ^ 2) := by
  sorry

/-- **Faster contacts** (rev3 L1638-1639, "faster contacts cost `O(η²/N)` per particle"; B.5.4): the
contacts of one particle with the labels `j ∈ P` at relative speeds `w_j ≥ N²` (each a sustained
approach as in `impulse_of_speed`) have total absolute impulse at most `C' η²/N`, `C'` depending
only on `C`. -/
theorem faster_contacts (C : ℝ) : ∃ C' : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε →
    ∀ P : Finset (Fin N), ∀ w : Fin N → ℝ, ∀ R R' : Fin N → ℝ → Pos, ∀ e : Fin N → Pos,
    ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ →
      (∀ j ∈ P, (N : ℝ) ^ 2 ≤ w j ∧ ‖e j‖ = 1 ∧
        (∀ s ∈ Set.Icc t₀ t₁, HasDerivAt (R j) (R' j s) s) ∧
        (∀ s ∈ Set.Icc t₀ t₁, w j / 2 ≤ inner ℝ (R' j s) (e j))) →
      ∑ j ∈ P, ∫ s in t₀..t₁, C / N * (ε + ‖R j s‖) ^ (-(2 : ℝ)) ≤
        C' * ((N : ℝ) * ε)⁻¹ / N := by
  sorry

end CoulombCutoff
