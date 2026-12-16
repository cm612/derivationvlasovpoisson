module

public import CoulombCutoff.Short.S5Consequences.Neighbours

/-!
# Remark 6: traversal of the annulus

Realises "A visiting pair contributes at least one to `H_ij(0) + r⁻¹ ∫_0^T H_ij(t) dt` by
traversal of the annulus" (rev4 L781-782, R4.5.2, Q12; node A.S5.7).

Lean form: a deterministic statement about any particle flow, with *no* hypothesis on the
cutoff kernel and no restriction `r ≥ ε`: if `|x_i - x_j| ≤ r` at some `t ∈ [0, T]`, then either
`|x_i - x_j|(0) ≤ 2r` (so `H_ij(0) ≥ 1`) or the pair crosses the annulus `r ≤ |x| ≤ 2r`, which
takes `∫ |v_i| + |v_j| ≥ ∫ |ẋ_i - ẋ_j| ≥ r` over a time set where `|x_i - x_j| ≤ 2r`, so that
`r⁻¹ ∫ H_ij ≥ 1`.
Differs from the paper (Q12): the paper speaks of near-rectilinear motion; the proof only
needs `|ẋ_i - ẋ_j| ≤ |v_i| + |v_j|`, which holds for the particle system whatever `K_ε`.

Main declarations: `visit_contributes_to_H`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Traversal of the annulus** (rev4 R4.5.2; A.S5.7): if the pair `(i, j)` is within `r` at some
time of `[0, T]`, then `1 ≤ H_ij(0) + r⁻¹ ∫_0^T H_ij(t) dt`. -/
theorem visit_contributes_to_H {N : ℕ} {Kε : Pos → Pos} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (Z₀ : Config N) (i j : Fin N) {T r : ℝ} (hT : 0 ≤ T)
    (hr : 0 < r)
    (hvisit : ∃ t ∈ Set.Icc (0 : ℝ) T, ‖(Φ t Z₀ i).1 - (Φ t Z₀ j).1‖ ≤ r) :
    1 ≤ pairH r Z₀ i j + r⁻¹ * ∫ t in Set.Icc (0 : ℝ) T, pairH r (Φ t Z₀) i j := by
  sorry

end CoulombCutoff
