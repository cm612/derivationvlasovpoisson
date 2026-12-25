module

public import ChaosF.Section9.Proofs.LngASourceMass
public import ChaosF.Section9.Proofs.LngASourceMeas

/-! # Part F, Section 9: mass of the source relation for a prescribed visit list -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set
open scoped ENNReal

theorem lngA_source_union (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ K : ℝ, 1 ≤ K → ∀ m : ℕ,
      ∀ L : Finset VisitTest, (∀ τ ∈ L, lngA_GridOk φ t₀ (sc xT N) N m τ) →
      ∀ y d : ℝ, 0 < y → 0 < d → K * y ≤ d / 4 → (∀ τ ∈ L, τ.B / τ.U ≤ d) → ∀ w : Phase,
        RepulsiveChaos.markLaw f t₀ {z | (w, z) ∈ lngA_source_rel φ t₀ (sc xT N) K y d L} ≤
          ENNReal.ofReal (C * K ^ 4 * (sc xT N * y ^ 2 * (∑ τ ∈ L, S9.cost τ) / d ^ 3)) := by
  obtain ⟨C, hC, N₀, hmass⟩ := lngA_source_mass T pad Cf cf
  refine ⟨C, hC, N₀, ?_⟩
  intro f hf φ hφ N hN₀ hN t₀ ht K hK m L hL y d hy hd hyd hstep w
  let ν := RepulsiveChaos.markLaw f t₀
  let E (τ : VisitTest) : Set Phase := {z | ∃ u' u, d ≤ |u - u'| ∧ τ.Hit φ t₀ K u' z ∧
    u ∈ Icc 0 (2 * sc xT N) ∧ ‖(ref φ t₀ u z).1 - (ref φ t₀ u w).1‖ ≤ K * y ∧
    ‖(ref φ t₀ u z).2 - (ref φ t₀ u w).2‖ ≤ K}
  let weight (τ : VisitTest) : ℝ := C * K ^ 4 * (sc xT N * y ^ 2 * S9.cost τ / d ^ 3)
  have hE : {z | (w, z) ∈ lngA_source_rel φ t₀ (sc xT N) K y d L} = ⋃ τ ∈ L, E τ := by
    ext z
    simp [lngA_source_rel, E]
  have hweight (τ : VisitTest) (hτ : τ ∈ L) : 0 ≤ weight τ := by
    obtain ⟨hlen, hU, _⟩ := lngA_grid_ok_facts hN (hL τ hτ)
    have hH : 0 ≤ sc xT N := Real.rpow_nonneg (Nat.cast_nonneg N) _
    dsimp [weight, S9.cost]
    positivity
  rw [hE]
  calc
    ν (⋃ τ ∈ L, E τ) ≤ ∑ τ ∈ L, ν (E τ) := measure_biUnion_finset_le _ _
    _ ≤ ∑ τ ∈ L, ENNReal.ofReal (weight τ) :=
      Finset.sum_le_sum fun τ hτ => hmass f hf φ hφ N hN₀ hN t₀ ht K hK m
        τ (hL τ hτ) y d hy hd hyd (hstep τ hτ) w
    _ = ENNReal.ofReal (∑ τ ∈ L, weight τ) := (ENNReal.ofReal_sum_of_nonneg hweight).symm
    _ = _ := by simp only [weight, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]

end ChaosF.Proofs
