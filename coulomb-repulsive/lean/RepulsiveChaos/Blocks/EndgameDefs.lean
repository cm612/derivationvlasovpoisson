module
public import RepulsiveChaos.Blocks.ImpulseDefs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Definitions of the endgame section, moved verbatim from `Blocks/Endgame.lean` (which imports this file). -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- B8: physical encounter bump using nominal block duration H, not t of the
prefix. Removal before addition is represented in the ordered trace. -/
noncomputable def encounterBump {N : ℕ} (ψ : Pos → ℝ) (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (u : ℝ) (z : Phase) : ℝ :=
  (bumpW b.δ N)^2 * ((es.map (fun e =>
    match e.cause with
    | .velocity _ => 0
    | .encounter _ j =>
      if u < e.time then
        ψ (((blockH N*bumpW b.δ N)⁻¹) • (z.1-u • z.2-(blockInitial b j).1)) *
        ψ ((bumpW b.δ N)⁻¹ • (z.2-(blockInitial b j).2))
      else 0)).sum)

def EntryBump (ψ : Pos → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧
  (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
  (∀ x, ‖x‖ ≤ 5 → ψ x=1) ∧
  (∀ x, 10 ≤ ‖x‖ → ψ x=0)

theorem entryBump_exists : ∃ ψ : Pos → ℝ, EntryBump ψ := by
  refine ⟨fun x => Real.smoothTransition (100 - ‖x‖ ^ 2), ?_⟩
  unfold EntryBump
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  · intro x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x hx
    dsimp only
    apply Real.smoothTransition.one_of_one_le
    have := norm_nonneg x
    nlinarith
  · intro x hx
    dsimp only
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [norm_nonneg x]

end RepulsiveChaos
