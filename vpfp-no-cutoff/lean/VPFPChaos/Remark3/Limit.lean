module

public import VPFPChaos.Remark3.RateBound

/-!
# Remark 3: the `R → ∞` limit and the bounded field

Proofs of `field_bounded_of` (R3.21, bounded field under `h ≤ Λ` and a tenth-moment bound) and related
results in the Remark 3 limit section.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open CoulombCutoff
open scoped NNReal ENNReal

namespace VPFPChaos.Remark3

/-- **R3.21 (`field_bounded_of`).** Where `h_t ≤ Λ` and `∫|v|^{10} h_t ≤ B`, the field `E[h]` is bounded at every `x`:
`field_sup_bound` for `q = h_t`. -/
theorem field_bounded_of (I : Interaction) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Λ B : ℝ), 0 < Λ → 0 ≤ B → ∀ (T : ℝ≥0) (fIn : Phase → ℝ)
    (h : ℝ → Phase → ℝ), IsSmoothProbSolution I T fIn h → ∀ t ∈ Ioo (0 : ℝ) T, (∀ z, h t z ≤ Λ) →
      ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * h t z) ≤ ENNReal.ofReal B →
      ∀ x : Pos, ‖fieldOf I h t x‖ ≤ C * (1 + Λ ^ (10 / 13 : ℝ) * B ^ (3 / 13 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := field_sup_bound I
  refine ⟨C, hC0, fun Λ B hΛ hB0 T fIn h hS t ht hle hmom x => ?_⟩
  have hm : Measurable (h t) := (slice_contDiff hS ht).continuous.measurable
  have hnn : ∀ z, 0 ≤ h t z := hS.nonneg t ht
  have hmass : ∫⁻ z in I.geom.domain, ENNReal.ofReal (h t z) ≤ 1 := (hS.mass t ht).le
  exact (hC Λ hΛ (h t) hm hnn hle hmass B hB0 hmom x).2
end VPFPChaos.Remark3
