module

public import CoulombCutoff.Long.S5Paths.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# rev3 §5.1: the motion of a finite group (Lemma 13, `lem:group`, node B.5.1)

Realises Lemma 13 of rev3 (L1536-1547): let `G` be odd with `|G(y)| ≤ C(ε + |y|)⁻²` and consider
`r` particles interacting through `G/N` with additional integrable accelerations `b_i` on
`I = [t_0, t_1]`; with mean `b̄ = r⁻¹ ∑ b_i` there is `C_r`, depending only on `C` and `r`, such that
`max_i sup_{t∈I} |V_i(t) - V_i(t_0) - ∫_{t_0}^t b̄| ≤ C_r(η + ∫_I ∑_i |b_i - b̄| ds)`,
`η² = 1/(Nε)`.  (The lemma applies "even to particles trapped in the core".)

Lean form: trajectories `X_i, V_i : ℝ → ℝ³` satisfying the integral equations
`V_i(t) = V_i(t_0) + ∫_{t_0}^t ((1/N)∑_{j≠i} G(X_i - X_j) + b_i)`, `X_i(t) = X_i(t_0) + ∫ V_i`
(so no differentiability of `V` is assumed; `b_i` interval integrable).
Differs from the paper: `G` is assumed measurable (implicit in the integrals); `N ≥ 1` and
`ε > 0` are explicit; `r ≥ 1`; `C_r` is chosen after `C, r` and before `N, ε, G`, as printed
("depending only on `C` and `r`"); `X_i` continuous on `I` (implied by the integral equation).

Main declarations: `GroupMotionStatement`, `group_motion`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Lemma 13** (rev3 L1536-1547; B.5.1); see the module docstring. -/
def GroupMotionStatement : Prop :=
  ∀ C : ℝ, ∀ r : ℕ, 1 ≤ r → ∃ Cr : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε →
  ∀ G : Pos → Pos, Measurable G → (∀ y, G (-y) = -G y) →
  (∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) →
  ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → ∀ X V b : Fin r → ℝ → Pos,
    (∀ i, IntervalIntegrable (b i) volume t₀ t₁) →
    (∀ i, ContinuousOn (X i) (Set.Icc t₀ t₁)) →
    (∀ i, ∀ t ∈ Set.Icc t₀ t₁, X i t = X i t₀ + ∫ s in t₀..t, V i s) →
    (∀ i, ∀ t ∈ Set.Icc t₀ t₁, V i t = V i t₀ + ∫ s in t₀..t,
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s)) →
    ∀ i, ∀ t ∈ Set.Icc t₀ t₁,
      ‖V i t - V i t₀ - ∫ s in t₀..t, (r : ℝ)⁻¹ • ∑ j, b j s‖ ≤
        Cr * (((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) +
          ∫ s in t₀..t₁, ∑ j, ‖b j s - (r : ℝ)⁻¹ • ∑ k, b k s‖)

/-- **Mean-zero reduction** (rev3 L1549, "subtract the common acceleration `b̄`"; B.5.1,
sub-lemma of `group_motion`; risk L): `group_motion` follows from the same statement restricted to
`∑_i b_i = 0`.  Informal proof: replace `V_i` by `V_i - ∫_{t_0}^t b̄` and `b_i` by `b_i - b̄`; the
positions change by a common (time-dependent) translation `∫∫ b̄` that does not affect the
differences `X_i - X_j` in `G (X_i - X_j)`, the integral equations persist, and the right-hand side
`∫ ∑ |b_i - b̄|` is unchanged. -/
def GroupMotionMeanZeroStatement : Prop :=
  ∀ C : ℝ, ∀ r : ℕ, 1 ≤ r → ∃ Cr : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, 0 < ε →
  ∀ G : Pos → Pos, Measurable G → (∀ y, G (-y) = -G y) →
  (∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) →
  ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → ∀ X V b : Fin r → ℝ → Pos,
    (∀ i, IntervalIntegrable (b i) volume t₀ t₁) → (∀ s, ∑ j, b j s = 0) →
    (∀ i, ContinuousOn (X i) (Set.Icc t₀ t₁)) →
    (∀ i, ∀ t ∈ Set.Icc t₀ t₁, X i t = X i t₀ + ∫ s in t₀..t, V i s) →
    (∀ i, ∀ t ∈ Set.Icc t₀ t₁, V i t = V i t₀ + ∫ s in t₀..t,
        ((N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, G (X i s - X j s) + b i s)) →
    ∀ i, ∀ t ∈ Set.Icc t₀ t₁,
      ‖V i t - V i t₀‖ ≤
        Cr * (((N : ℝ) * ε) ^ (-(1 / 2 : ℝ)) + ∫ s in t₀..t₁, ∑ j, ‖b j s‖)

/-- rev3 L1549 (B.5.1), risk L; see `GroupMotionMeanZeroStatement`. -/
theorem group_motion_of_mean_zero (h : GroupMotionMeanZeroStatement) : GroupMotionStatement := by
  sorry

/-- **Pair impulse** (rev3 L1560-1563, "the projection of a relative position ... has derivative at
least `AB/2`"; B.5.1, sub-lemma of `group_motion`; risk M): if the relative position `y` of two
particles has `HasDerivAt y (v s) s` and its projection on a unit vector `e` has derivative
`⟪v, e⟫ ≥ w/2 > 0` on `[t_0, t_1]`, then `∫ |G(y)| ≤ 4C/(w ε)` for `|G| ≤ C (ε + |·|)^{-2}`
(so the impulse `N⁻¹ ∫|G(y)|` is `≤ 4 C η²/w`).  Informal proof: substitute `u = ⟪y(s), e⟫`
(strictly increasing, `du ≥ (w/2) ds`), `|y| ≥ |u|`, and `∫_ℝ (ε + |u|)^{-2} du = 2/ε`. -/
def GroupPairImpulseStatement : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∀ G : Pos → Pos, (∀ y, ‖G y‖ ≤ C * (ε + ‖y‖) ^ (-(2 : ℝ))) →
  ∀ t₀ t₁ : ℝ, t₀ ≤ t₁ → ∀ y v : ℝ → Pos, ∀ e : Pos, ‖e‖ = 1 → ∀ w : ℝ, 0 < w →
    (∀ s ∈ Set.Icc t₀ t₁, HasDerivAt y (v s) s) → (∀ s ∈ Set.Icc t₀ t₁, w / 2 ≤ inner ℝ (v s) e) →
    ∫ s in t₀..t₁, ‖G (y s)‖ ≤ 4 * C / (w * ε)

/-- rev3 L1560-1563 (B.5.1), risk M; see `GroupPairImpulseStatement`. -/
theorem group_pair_impulse : GroupPairImpulseStatement := by
  sorry

/-- **Mean-zero case of Lemma 13** (rev3 L1549-1563; B.5.1; risk H).  Route: induction on `r`,
projection on the relative velocity, using `group_pair_impulse` (impulse between two separating
components).  Informal proof: for `r ≥ 2` and `B = η + ∫ ∑|b_i|` (mean-zero case), fix `A` large;
before the first time the velocity diameter reaches `r A B` every velocity is within `r A B` of the
(constant) mean; at that time connect velocities within `A B` (graph on `r` labels, disconnected),
stop when the total absolute impulse between components reaches `B`; the components have external
accelerations of `L¹` norm `≤ 6B` after centring, so the induction hypothesis (for `r' < r`, constant
`C'_r` independent of `A`) bounds later velocity changes of each component by `C'_r B`; for
`A > 4 C'_r` the relative positions of components separate with projection derivative `≥ AB/2`,
`group_pair_impulse` bounds each pair's impulse by `4C η²/(A B) ≤ B/(2 r²)` for `A` large (using
`η² ≤ B²`... i.e. `η ≤ B`), which excludes the stop; hence the diameter stays `< r A B` and each
`|V_i - V_i(t_0)| ≤ r A B`. -/
theorem group_motion_mean_zero : GroupMotionMeanZeroStatement := by
  sorry

/-- rev3 Lemma 13 (`lem:group`, L1536-1547; B.5.1): `group_motion_of_mean_zero` and
`group_motion_mean_zero`. -/
theorem group_motion : GroupMotionStatement :=
  group_motion_of_mean_zero group_motion_mean_zero

end CoulombCutoff
