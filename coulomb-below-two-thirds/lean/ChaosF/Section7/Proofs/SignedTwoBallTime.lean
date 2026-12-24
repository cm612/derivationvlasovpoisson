module

public import ChaosF.Section7.Proofs.SignedTwoBall
public import ChaosF.Section7.Proofs.TwoVisitOccupation

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- The repeated-source cost across the common endpoint. The unweighted
double occupation has mass proportional to the smaller radius cubed
times the larger radius squared. No speed box is needed here. -/
theorem signed_two_ball_rectangle {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a b h h' : ℝ} (ha : a ∈ paddedWindow T pad)
    (hw₁ : ∀ s ∈ Icc (0:ℝ) h, b-s ∈ paddedWindow T pad)
    (hw₂ : ∀ t ∈ Icc (0:ℝ) h', b+t ∈ paddedWindow T pad)
    (hsmall : ∀ s ∈ Icc (0:ℝ) h, ∀ t ∈ Icc (0:ℝ) h', Cf*(s+t)^2 ≤ 1/4)
    (μ : Measure Phase) (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f a)
    (x y : ℝ → Pos) (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    (∫⁻ s in Icc (0:ℝ) h, ∫⁻ t in Icc (0:ℝ) h',
      μ {z | ‖(φ (b-s) a z).1-x (b-s)‖ ≤ r ∧ ‖(φ (b+t) a z).1-y (b+t)‖ ≤ R}) ≤
      ENNReal.ofReal (4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)*
        (min r R)^3*(max r R)^2) := by
  let M := max r R
  let C := coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2
  let D := 8*K*C*(min r R)^3*M^3
  have hM : 0 < M := hr.trans_le (le_max_left _ _)
  have hC : 0 ≤ C := add_nonneg (coarseMassK_nonneg Cf cf hf.C_pos.le)
    (by have := hf.C_pos; positivity)
  have hD : 0 ≤ D := by
    have := lt_min hr hR
    unfold D
    positivity
  refine (visit_rectangle_weighted M D h h' hM hD _ (fun s hs t ht => ?_)).trans_eq ?_
  · have he : b+t-(b-s) = s+t := by ring
    have hb : b-s ≤ b+t := by linarith [hs.1,ht.1]
    have hsm : Cf*(b+t-(b-s))^2 ≤ 1/4 := by rw [he]; exact hsmall s hs t ht
    have hv := signed_two_ball_kernel hf hφ ha (hw₁ s hs) (hw₂ t ht) hb hsm μ K hK hμ
      (x (b-s)) (y (b+t)) r R hr hR
    rw [he,←add_assoc] at hv
    exact hv
  · congr 1
    change D/(2*M)=4*K*C*(min r R)^3*M^2
    unfold D
    field_simp [hM.ne']
    <;> ring

end ChaosF.S7
