module

public import ChaosF.MathlibImports
public import RepulsiveChaos.Blocks.Impulse

@[expose] public section

/-! Part F, Level 1: the definitions of the statement files, moved verbatim, so that proof files can use them without importing
open statements. -/

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace PartF.Level1

open RepulsiveChaos

/-- radial vector field `x ↦ k(|x|) x/|x|` with `0 ↦ 0`: the form of `K_ε`, `D`, `K̃_ρ` (TeX L68-99: `K_ε(x) = ε⁻² g(|x|/ε) x/|x|`). -/
noncomputable def radialField (k : ℝ → ℝ) (x : Pos) : Pos :=
  if x = 0 then 0 else (k ‖x‖ / ‖x‖) • x

/-- clipping of a vector at radius `s` (`F71`, "projected on `B(0, 2t_*)`"). -/
noncomputable def clipVec (s : ℝ) (a : Pos) : Pos := if ‖a‖ ≤ s then a else (s / ‖a‖) • a

/-- The time marker `w_ik^s(E)` of the paper (L6869-6890): `w = ∫ ψ(ξ) sup_{t ∈ [a,T]} E(t) ω(R⁻¹ |x_ik(t) + R ξ|) dξ`, `ψ` a probability density on `|ξ| ≤ 1/10`, `ω` a smooth cut-off, `= 1` on `[0,3.2]`, `= 0` on `[3.8,∞)`;
the supremum is inside the `ξ`-integral (no maximising time is differentiated). -/
noncomputable def markerW (E : ℝ → ℝ) (x : ℝ → Pos) (R : ℝ) (ω : ℝ → ℝ) (ψ : Pos → ℝ) (a T : ℝ) : ℝ :=
  ∫ ξ, ψ ξ * ⨆ t : Icc a T, E t * ω (R⁻¹ * ‖x t + R • ξ‖)

end PartF.Level1
