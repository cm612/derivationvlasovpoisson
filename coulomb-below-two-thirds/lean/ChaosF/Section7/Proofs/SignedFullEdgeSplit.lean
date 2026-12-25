module

public import ChaosF.Section7.Proofs.SignedCubeShellEnvelope
public import ChaosF.Section7.Proofs.SignedSuffixEncounter

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

/-- Exact three-way time split of the full edge. The middle interval
is the only one that overlaps the impulse integral. -/
theorem signed_full_edge_split {F : Pred} {N : ℕ} (L : Restart N) {Λ : ℝ}
    (hL : L.Ok F Λ) {T pad : ℝ} (hφ : ReferenceFlow T pad F.E.f F.E.φ)
    (ha : L.I.a ∈ paddedWindow T pad) (hW : Icc F.α F.θ ⊆ paddedWindow T pad)
    (hR : 0 < scRf N) (z w : Phase) :
    let g := fun t => ((scRf N+‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a w).1‖)^3)⁻¹
    coarseB F N L.I.a z w =
      (charge N*scTau N)*((∫ t in Icc F.α L.I.a,g t)+(∫ t in Icc L.I.a L.I.b,g t)+
        (∫ t in Icc L.I.b F.θ,g t)) := by
  let g := fun t => ((scRf N+‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a w).1‖)^3)⁻¹
  have hb : L.I.b ≤ F.θ := hL.suffix.trans hL.stop
  have hc (z' : Phase) : ContinuousOn (fun t => (F.E.φ t L.I.a z').1) (Icc F.α F.θ) :=
    (show ContinuousOn (fun t => F.E.φ t L.I.a z') (Icc F.α F.θ) from fun t ht =>
      (hφ.deriv L.I.a ha t (hW ht) z').continuousAt.continuousWithinAt).fst
  have hgc : ContinuousOn g (Icc F.α F.θ) :=
    (((continuousOn_const.add ((hc z).sub (hc w)).norm).pow 3).inv₀
      (fun _ _ => pow_ne_zero _ (add_pos_of_pos_of_nonneg hR (norm_nonneg _)).ne'))
  have hI (a b : ℝ) (hab : a ≤ b) (hsub : Icc a b ⊆ Icc F.α F.θ) : IntervalIntegrable g volume a b :=
    (hgc.mono (by rwa [uIcc_of_le hab])).intervalIntegrable
  have hI₁ := hI F.α L.I.a hL.start (Icc_subset_Icc le_rfl (hL.order.trans hb))
  have hI₂ := hI L.I.a L.I.b hL.order (Icc_subset_Icc hL.start hb)
  have hI₃ := hI L.I.b F.θ hb (Icc_subset_Icc (hL.start.trans hL.order) le_rfl)
  have he (a b : ℝ) (hab : a ≤ b) : (∫ t in a..b, g t) = ∫ t in Icc a b, g t := by
    rw [intervalIntegral.integral_of_le hab,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  unfold coarseB
  change charge N*scTau N*(∫ t in Icc F.α F.θ,g t) = _
  rw [← he F.α F.θ (hL.start.trans (hL.order.trans hb)),
    ← he F.α L.I.a hL.start, ← he L.I.a L.I.b hL.order, ← he L.I.b F.θ hb,
    intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂,
    intervalIntegral.integral_add_adjacent_intervals (hI₁.trans hI₂) hI₃]

end ChaosF.S7
