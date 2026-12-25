module

public import ChaosF.Section7.Proofs.SignedRepeatedOccupation

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- The repeated-source bound in physical time. Distinct fixed marks
are allowed for the two occupations, which is needed when the source
is not immediately adjacent to the receiving vertex in the tree. -/
theorem signed_adjacent_occupation {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {a b c d : ℝ} (ha : a ∈ paddedWindow T pad) (hbc : b ≤ c) (hcd : c ≤ d)
    (hW : Icc b d ⊆ paddedWindow T pad) (hsmall : Cf*(d-b)^2 ≤ 1/4)
    (μ : Measure Phase) [SFinite μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f a)
    (x y : Phase) (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    (∫⁻ z, (∫⁻ s in Icc b c,
      if ‖(φ s a z).1-(φ s a x).1‖ ≤ r then (1:ℝ≥0∞) else 0) *
      (∫⁻ t in Icc c d, if ‖(φ t a z).1-(φ t a y).1‖ ≤ R then (1:ℝ≥0∞) else 0) ∂μ) ≤
      ENNReal.ofReal (4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)*
        (min r R)^3*(max r R)^2) := by
  have h₁ (s) (hs : s∈Icc (0:ℝ) (c-b)) : c-s∈paddedWindow T pad :=
    hW ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have h₂ (t) (ht : t∈Icc (0:ℝ) (d-c)) : c+t∈paddedWindow T pad :=
    hW ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have h₃ (s) (hs : s∈Icc (0:ℝ) (c-b)) (t) (ht : t∈Icc (0:ℝ) (d-c)) :
      Cf*(s+t)^2 ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hs.1,ht.1])
      (show s+t≤d-b by linarith [hs.2,ht.2]) 2) hf.C_pos.le).trans hsmall
  have h' := signed_repeated_occupation hf hφ ha (sub_nonneg.mpr hbc) (sub_nonneg.mpr hcd)
    h₁ h₂ h₃ μ K hK hμ x y r R hr hR
  have hminus (g : ℝ → ℝ≥0∞) :
      (∫⁻ s in Icc (0:ℝ) (c-b), g (visitClock c (-1) (c-b) s)) = ∫⁻ s in Icc b c, g s := by
    have he : (fun s : ℝ => c-s) ⁻¹' Icc b c = Icc (0:ℝ) (c-b) := by
      ext t
      simp only [mem_preimage,mem_Icc]
      constructor <;> intro ht <;> exact ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
    have hq := (volume : Measure ℝ).measurePreserving_sub_left c
    have hEquality := hq.setLIntegral_comp_preimage_emb (MeasurableEquiv.subLeft c).measurableEmbedding
      g (Icc b c)
    rw [he] at hEquality
    refine (lintegral_congr_ae ?_).trans hEquality
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with s hs
    rw [visitClock_eq c (-1) (c-b) hs]
    congr 1
    ring
  have hplus (g : ℝ → ℝ≥0∞) :
      (∫⁻ t in Icc (0:ℝ) (d-c), g (visitClock c 1 (d-c) t)) = ∫⁻ t in Icc c d, g t := by
    have he : (fun t : ℝ => c+t) ⁻¹' Icc c d = Icc (0:ℝ) (d-c) := by
      ext t
      simp only [mem_preimage,mem_Icc]
      constructor <;> intro ht <;> exact ⟨by linarith [ht.1,ht.2],by linarith [ht.1,ht.2]⟩
    have hq := measurePreserving_add_left (volume : Measure ℝ) c
    have hEquality := hq.setLIntegral_comp_preimage_emb (MeasurableEquiv.addLeft c).measurableEmbedding
      g (Icc c d)
    rw [he] at hEquality
    refine (lintegral_congr_ae ?_).trans hEquality
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
    rw [visitClock_eq c 1 (d-c) ht]
    simp
  refine le_trans (le_of_eq ?_) h'
  apply lintegral_congr
  intro z
  have hm := hminus (fun s => if ‖(φ s a z).1-(φ s a x).1‖ ≤ r then (1:ℝ≥0∞) else 0)
  have hp := hplus (fun t => if ‖(φ t a z).1-(φ t a y).1‖ ≤ R then (1:ℝ≥0∞) else 0)
  exact (congrArg₂ (·*·) hm hp).symm

end ChaosF.S7
