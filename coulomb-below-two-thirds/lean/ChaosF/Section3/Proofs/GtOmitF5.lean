module

public import ChaosF.Section3.Proofs.GtOmitF4
public import ChaosF.Section3.Proofs.GtOmitF2

/-! # The omitted fields of `groups_tests` (`GtOmitF5`), first piece: the secondary tracks

The `tracks` field for `κ = .secondary` (width `10⁴ tubeWidth(N^{ebs})`, duration `h₀/U`): the
labels of the tube are secondary labels, and the chain count `gf_count_sec` bounds them. The box
conditions and the mass exponent are taken as hypotheses here; `gg_omit` discharges them. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 RepulsiveChaos

/-- The secondary tube count of a test: at most the chain count `b` for `gt_RDs`. -/
lemma gf_tracks_sec {N : ℕ} (hN : 1 ≤ N) (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N)
    (O' : Finset (Fin N)) (m₀ : ℕ) (C₀ : ℝ) (b : ℕ) (hC : (10 : ℝ) ^ 13 ≤ C₀)
    (hO : ∀ i, i ∉ O' → (group φ t₀ Z i).card ≤ m₀)
    (hch : gf_ChainH φ t₀ Z O' m₀ (gt_RDs φ N t₀) C₀ (1 + eh0 + 2 * ebs) b)
    (u₁ u₂ U : ℝ) (z : Phase) (hU : 0 < U) (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂)
    (hu₂ : u₂ ≤ 3 * sc eH N) (hlen : (u₂ - u₁) * U ≤ sc eh0 N) (hz : ‖z.1‖ + ‖z.2‖ ≤ (N : ℝ) ^ 7)
    (hB0 : 0 < 10000 * tubeWidth N (sc ebs N) U) (hBU : 10000 * tubeWidth N (sc ebs N) U ≤ U)
    (hB8 : 1 / (N : ℝ) ^ 8 ≤ 10000 * tubeWidth N (sc ebs N) U) (hU5 : U ≤ (N : ℝ) ^ 5) :
    (tubeCount φ t₀ Z (live O' fun j => cls φ t₀ Z m₀ O' j = .secondary ∧
        ¬ AddMedium φ t₀ Z m₀ O' j) (Icc u₁ u₂) (10000 * tubeWidth N (sc ebs N) U) U z).card ≤ b := by
  set B := 10000 * tubeWidth N (sc ebs N) U with hBdef
  have hsub1 := gf_tube_sub φ t₀ Z O' m₀ hO
    (fun j => cls φ t₀ Z m₀ O' j = .secondary ∧ ¬ AddMedium φ t₀ Z m₀ O' j) u₁ u₂ B U z
  have hmq0 := gf_mq_tube hN ebs z u₁ (u₂ - u₁) U hU (by linarith) hlen
  have hmq : (N : ℝ) * gt_mq ⟨z, u₁, u₂ - u₁, B, U⟩ ≤ C₀ * (N : ℝ) ^ (1 + eh0 + 2 * ebs) := by
    have hpos : 0 ≤ (N : ℝ) ^ (1 + eh0 + 2 * ebs) := Real.rpow_nonneg (by positivity) _
    exact hmq0.trans (mul_le_mul_of_nonneg_right hC hpos)
  have hg : GtBox N ⟨z, u₁, u₂ - u₁, B, U⟩ :=
    gf_box_tube hN z u₁ u₂ B U hz hu₁ hu₁₂ hu₂ hB0 hBU hB8 hU5
  have hcount := gf_count_sec φ t₀ Z O' m₀ C₀ (1 + eh0 + 2 * ebs) b hch _ hg hmq
  have hc1 := Finset.card_le_card hsub1
  refine le_trans hc1 (le_trans (Finset.card_le_card ?_) hcount)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, hj.2.1, (gf_cls_sec_iff φ t₀ Z m₀ O' j).1 hj.2.2.1.1, hj.2.2.2⟩

end ChaosF.Proofs
