module

public import ChaosF.Section3.HistoryDefs

/-! # Part F, Section 3: bounds for the regular particles (L1766-1947; node F-G15), definitions -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S3

variable {N : ℕ}

/-- The physical equations on the block, and its data. -/
structure Block.Physical (T pad : ℝ) (f : ℝ → Phase → ℝ) (D : Block N) : Prop where
  flow : ReferenceFlow T pad f D.φ
  start : D.t₀ ∈ Icc 0 T
  range : 0 ≤ D.tf ∧ D.tf ≤ 2 * sc eH N
  beta : BetaRange D.β
  cut : Cutoff D.ζ
  system : Sparse.IsSystem D.ζ D.ε Finset.univ 0 D.tf D.γ (fun _ _ => 0)
  omitted : GroupClosed D.φ D.t₀ (D.γ 0) D.O

/-- The fixed-time force tests above the distance `b`, integrated up to the stop (L1862-1868), for the actual path: `Λ` is a power of the logarithm, and
`Λ₀` a constant ("the absolute force rows are bounded", used without logarithms in `groups:ext`). -/
structure Block.ForceTests (f : ℝ → Phase → ℝ) (D : Block N) (Λ Λ₀ : ℝ) : Prop where
  signed : ∀ j, ∀ t₁ ∈ Icc 0 D.tf, ∀ t₂ ∈ Icc t₁ D.tf,
    ∫ u in t₁..t₂, ‖charge N • ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ sc eb N < D.r u i j), coreForce D.ζ D.ε ((D.γ u j).1 - (D.γ u i).1) -
        E f (D.t₀ + u) (D.γ u j).1‖ ≤
      Λ * (t₂ - t₁ + (N : ℝ) ^ (-10 : ℝ)) * (sc eb N + Real.sqrt (likelihoodScale N * charge N / sc eb N) + likelihoodScale N * charge N / sc eb N ^ 2)
  absolute : ∀ j, ∀ t₁ ∈ Icc 0 D.tf, ∀ t₂ ∈ Icc t₁ D.tf,
    ∫ u in t₁..t₂, ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ sc eb N < D.r u i j), D.F u i j ≤ Λ₀ * (t₂ - t₁ + (N : ℝ) ^ (-10 : ℝ))

namespace Entries
variable (D : Block N) (H : Entries N)

/-- `\hat e_i = 3(δ°_i + 𝒜_i)` with the value at the time `t`, `d_s` for a secondary target; `h_i = max(h_s, min(h₀, b/\hat e_i))`. -/
noncomputable def eHat (t : ℝ) (i : Fin N) : ℝ := if D.kind i = .secondary then sc eds N else 3 * (D.δ₀ i + H.Amax D t i)
noncomputable def hi (t : ℝ) (i : Fin N) : ℝ := max (sc ehs N) (min (sc eh0 N) (sc eb N / H.eHat D t i))

/-- The regular partners of `i` in other groups, within `b`, displaced sources excluded. -/
noncomputable def partners (u : ℝ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ ¬ H.Displaced D u j ∧ D.r u i j ≤ sc eb N

/-- `I_i` and `J_i` on `[t₁,t₂]`: the impulse and the absolute score work from the regular partners. -/
noncomputable def crossI (t₁ t₂ : ℝ) (i : Fin N) : ℝ := ∫ u in t₁..t₂, ∑ j ∈ H.partners D u i, D.F u i j
noncomputable def crossJ (f : ℝ → Phase → ℝ) (t₁ t₂ : ℝ) (i : Fin N) : ℝ :=
  ∫ u in t₁..t₂, ∑ j ∈ H.partners D u i, D.F u i j * ‖score f (D.t₀ + u) (D.γ u i) - score f (D.t₀ + u) (D.γ u j)‖

/-- The impulse within `b` between distinct regular groups on the pairs with at least one displaced endpoint. -/
noncomputable def displacedImpulse (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, ∑ i ∈ Finset.univ.filter (fun i => H.Displaced D u i),
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u ∧ j ∉ D.grp i ∧ D.r u i j ≤ sc eb N), D.F u i j

/-- `Y'` for the group of a secondary label `j`: its mixed impulse and the impulse within `b` from regular displaced labels outside the group, up to the time `t`. -/
noncomputable def Ysec (t : ℝ) (j : Fin N) : ℝ := ∑ i ∈ D.grp j, (H.A D t i + H.Cimp D t i)

/-- **The bounds for regular particles.** -/
structure RegularBounds (f : ℝ → Phase → ℝ) (C c : ℝ) (m : ℕ) : Prop where
  /-- `II:eq:regular`. -/
  velocity : ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ H.entry D j → ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ guard N (D.kind j)
  position : ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ H.entry D j → ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 2 * sc eH N * guard N (D.kind j)
  /-- `pc:velocity`, `pc:shift`, and the improved guard. -/
  velocity' : ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ H.entry D j → D.kind j ≠ .secondary →
    ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ H.A D u j + H.Cimp D u j + (N : ℝ) ^ (-c) * (D.δ₀ j + H.Amax D u j) ∧
    ‖(D.γ u j).2 - (D.bar u j).2‖ ≤ 5 / 2 * (D.δ₀ j + H.Amax D u j)
  shift : ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ H.entry D j → D.kind j ≠ .secondary →
    ‖(D.γ u j).1 - (D.bar u j).1‖ ≤ 5 * sc eH N * (D.δ₀ j + H.Amax D u j)
  /-- `II:eq:occupation`. -/
  occupation : ∀ u ∈ Icc 0 D.tf, ∀ x : Pos, ∑ j ∈ Finset.univ.filter (fun j => j ∉ H.cur D u), ((1 + ‖x - (D.γ u j).1‖ / D.ε) ^ 3)⁻¹ ≤ C * logScale N ^ 4
  /-- `II:eq:regularcross`; for primary targets `U_*` replaces `U_m`. -/
  cross : ∀ i, ∀ t₁ ∈ Icc 0 D.tf, ∀ t₂ ∈ Icc t₁ D.tf, t₂ ≤ H.entry D i →
    H.crossI D t₁ t₂ i ≤ C * logScale N ^ m * (charge N / D.ε) *
        (1 / sc (if D.kind i = .primary then eU else eUm) N + (t₂ - t₁) / H.hi D t₂ i) ∧
      H.crossJ D f t₁ t₂ i ≤ C * logScale N ^ m * (charge N / D.ε) * (1 + (t₂ - t₁) / H.hi D t₂ i)
  displaced : ∀ t ∈ Icc 0 D.tf, H.displacedImpulse D t ≤ C * H.Y D t
  /-- A secondary group enters by the velocity rule only if `Y' ≳ d_s`. -/
  secondary : ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ H.entry D j → D.kind j = .secondary → sc eds N / 2 ≤ ‖(D.γ u j).2 - (D.bar u j).2‖ → sc eds N ≤ C * H.Ysec D u j
  /-- `groups:ext`. -/
  exterior : ∀ n t, H.Current D n t → ((H.before D n).card : ℝ) ≤ D.k → H.extB D t + H.extU D n t ≤ C * (D.k * sc eH N + H.Y D t)

end Entries

end S3

end ChaosF
