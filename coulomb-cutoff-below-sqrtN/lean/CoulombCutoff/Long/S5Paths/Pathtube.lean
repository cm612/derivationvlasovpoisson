module

public import CoulombCutoff.Long.S5Paths.Impulse

/-!
# rev3 §5.2: the path tube estimate (`eq:pathtube`, node B.5.5)

Realises `eq:pathtube` (rev3 L1642-1655): on an interval `J` of length at most `C H`, fix `z` and a
path `e` starting at zero with Lipschitz constant at most `C η`.  For an independent mark `z'` with
the reference law at the start, `W ≥ η` and `l ≲ H W`,
`ℙ(d(z, z') ≤ C W, min_{s∈J} |x_s(z) + e(s) - x_s(z')| ≤ l) ≲ H W min(W³, 1) l²`.
Proof: relative speeds are `O(W)`; a mesh of step `l/W` suffices; the spatial and phase densities give
the result at each mesh point with the balls enlarged.

Lean form: the start is any time `t_0 ∈ [0, T]` (global start `t_0 = 0`, local starts at deterministic
times), the reference law at the start is `μ_{t_0} = g_{t_0} dz`, `x_s(z) = refPos φ t_0 s z`; all the
constants `C` of the printed statement are one comparison constant `Cp ≥ 1` (given first) and
`≲` is a constant `C` chosen after `Cp` and before `f, N, K_ε`.
Differs from the paper: the interval is `[0, L_J]` in elapsed time with `L_J ≤ Cp H`, `t_0 + L_J ≤ T`;
the hypothesis `H ≤ 1` is added (all uses of the paper have `H ≤ 1`: global `H = 1`, local
`H = R/min(U,1) ≤ 1` since `U ≥ R`); the path `e` is `Cp η`-Lipschitz as `|e(s) - e(s')| ≤ Cp η |s - s'|`.

Main declarations: `PathtubeStatement`, `pathtube_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:pathtube`** (rev3 L1642-1655; B.5.5); see the module docstring. -/
def PathtubeStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cp : ℝ, 1 ≤ Cp → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε →
    ∀ t₀ ∈ Set.Icc (0 : ℝ) T, ∀ H LJ Wsp l : ℝ, 0 < H → H ≤ 1 → 0 ≤ LJ → LJ ≤ Cp * H →
      t₀ + LJ ≤ T → etaScale β N ≤ Wsp → 0 < l → l ≤ Cp * H * Wsp →
    ∀ z : Phase, ∀ e : ℝ → Pos, e 0 = 0 →
      (∀ s s', ‖e s - e s'‖ ≤ Cp * etaScale β N * |s - s'|) →
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t₀
          {z' | phaseDist z z' ≤ Cp * Wsp ∧ ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos φ t₀ s z + e s - refPos φ t₀ s z'‖ ≤ l} ≤
        ENNReal.ofReal (C * H * Wsp * min (Wsp ^ 3) 1 * l ^ 2)

/-- rev3 `eq:pathtube` (L1642-1655; B.5.5). Route: mesh of step `l/W`, phase density bound. -/
theorem pathtube_bound : PathtubeStatement := by
  sorry

end CoulombCutoff
