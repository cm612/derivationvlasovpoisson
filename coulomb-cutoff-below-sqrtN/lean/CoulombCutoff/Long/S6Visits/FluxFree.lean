module

public import CoulombCutoff.Setting.Data

/-!
# The free-streaming flux integrand (rev3 `eq:flux`, auxiliary)

Auxiliary file for `Flux.lean` and `SumProb.lean` (rev3 L2030-2038; node B.6.1): the integrand
`|v - v'| W(x - tv, v) W(x - tv', v')` of the free-streaming flux, its continuity, and the passage
from the finiteness of its lower integral over `[0, T] × ℝ⁹` (`flux_free_lintegral_lt_top`, taken as a
hypothesis here) to integrability on `[a, b] × ℝ⁹` and to integrable domination.

Main declarations: `visitFluxFree`, `visitFluxFree_integrable`, `visitFluxFree_integrable_of_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The free-streaming flux integrand `|v - v'| W(x - tv, v) W(x - tv', v')` at `(t, (x, v, v'))`
(rev3 L2030-2038; B.6.1). -/
noncomputable def visitFluxFree (W : Phase → ℝ) (t : ℝ) (q : Pos × Pos × Pos) : ℝ :=
  ‖q.2.1 - q.2.2‖ * W (q.1 - t • q.2.1, q.2.1) * W (q.1 - t • q.2.2, q.2.2)

/-- The free flux integrand is continuous in `(t, q)` when `W` is. -/
theorem visitFluxFree_continuous {W : Phase → ℝ} (hW : Continuous W) :
    Continuous (fun p : ℝ × (Pos × Pos × Pos) => visitFluxFree W p.1 p.2) := by
  unfold visitFluxFree
  fun_prop

/-- The free flux integrand is nonnegative for a positive `W`. -/
theorem visitFluxFree_nonneg {W : Phase → ℝ} (hW : ∀ z, 0 < W z) (t : ℝ) (q : Pos × Pos × Pos) :
    0 ≤ visitFluxFree W t q := by
  unfold visitFluxFree
  have := hW (q.1 - t • q.2.1, q.2.1)
  have := hW (q.1 - t • q.2.2, q.2.2)
  positivity

/-- Integrability of the free flux integrand on `[0, T] × ℝ⁹` from the finiteness of its iterated
lower integral. -/
theorem visitFluxFree_integrable {W : Phase → ℝ} (hWc : Continuous W) (hW : ∀ z, 0 < W z) {T : ℝ}
    (hfin : ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ q : Pos × Pos × Pos,
      ENNReal.ofReal (visitFluxFree W t q) < ⊤) :
    Integrable (fun p : ℝ × (Pos × Pos × Pos) => visitFluxFree W p.1 p.2)
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod volume) := by
  have hc := visitFluxFree_continuous hWc
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  rw [lintegral_prod _ hc.measurable.eNorm.aemeasurable]
  refine lt_of_le_of_lt (le_of_eq ?_) hfin
  refine lintegral_congr fun t => lintegral_congr fun q => ?_
  rw [Real.eNorm_eq_ofReal (visitFluxFree_nonneg hW t q)]

/-- Domination by the free flux integrand gives integrability on `[a, b] × ℝ⁹`, `[a, b] ⊆ [0, T]`
(auxiliary; B.6.1). -/
theorem visitFluxFree_integrable_of_le {W : Phase → ℝ} (hWc : Continuous W) (hW : ∀ z, 0 < W z)
    {T : ℝ} (hfin : ∫⁻ t in Set.Icc (0 : ℝ) T, ∫⁻ q : Pos × Pos × Pos,
      ENNReal.ofReal (visitFluxFree W t q) < ⊤)
    {G : ℝ → Pos × Pos × Pos → ℝ} (hG : AEStronglyMeasurable (fun p : ℝ × (Pos × Pos × Pos) =>
      G p.1 p.2) ((volume.restrict (Set.Icc (0 : ℝ) T)).prod volume)) {K : ℝ}
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ q, ‖G t q‖ ≤ K * visitFluxFree W t q) :
    Integrable (fun p : ℝ × (Pos × Pos × Pos) => G p.1 p.2)
      ((volume.restrict (Set.Icc (0 : ℝ) T)).prod volume) := by
  refine Integrable.mono' ((visitFluxFree_integrable hWc hW hfin).const_mul K) hG ?_
  have hmem : ∀ᵐ p ∂((volume.restrict (Set.Icc (0 : ℝ) T)).prod
      (volume : Measure (Pos × Pos × Pos))), p.1 ∈ Set.Icc (0 : ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hmem] with p hp
  exact hle p.1 hp p.2

end CoulombCutoff
