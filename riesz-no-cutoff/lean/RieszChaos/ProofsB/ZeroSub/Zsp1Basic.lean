module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp1Aux
public import RieszChaos.ProofsB.ZeroSub.Zsp1Char
public import RieszChaos.ProofsB.ZeroSub.ZsbFrame
public import RieszChaos.ProofsB.FlatVlasovFrame
public import RieszChaos.ProofsB.Zero.ZlgSetup
public import RieszChaos.ProofsB.Zero.ZflFlow

/-! # L1 `zsp_1_basic`: the density, push-forward, derivative and weight bounds -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- Volume preservation of the characteristics of `f` (model: `zsb_volume`). -/
theorem zsp1_volume {Φ : ℝ → ℝ → Phase → Phase} (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    MeasurePreserving (Φ t s) (volume : Measure Phase) volume := by
  rw [zsb_frame_eq hα hf hΦ hs ht]
  exact FlatM4.pr_flow_measurePreserving hα hf (zlgPhi_spec hα hf).2 _ _

/-- L1. Model: `ZsbFrame` (`zsb_frame_eq`, `zsb_row_eq`), `ZsbTransport`, `BeKernel.bk_weight`,
`BackwardErrorFlow.bf_back_dist_le`. -/
theorem zsp_1_basic (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) :
    ZspBasic D F := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hΦ := D.frame.characteristics
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- density: `F_s = F_0 ∘ Φ_{0,s}`
    intro N hN s hs z
    exact zsp1_const_char hΦ (H.trans N hN) h0 hs z
  · -- push-forward of the mixture law by the frame
    intro N hN s hs t ht
    have hF := H.trans N hN
    have hd : ∀ z, F N s z = F N t (D.Φ t s z) := by
      intro z
      have c1 := zsp1_const_char hΦ hF h0 ht (D.Φ t s z)
      have c2 := hΦ.composition 0 h0 t ht s hs z
      have c3 := zsp1_const_char hΦ hF h0 hs z
      rw [c1, c2]
      exact c3
    exact FlatM4.pr_mp_withDensity (zsp1_volume hα hf hΦ hs ht) (H.meas N t ht).ennreal_ofReal
      (fun z => hd z)
  · -- uniform bound on the derivative of the backward flow
    obtain ⟨hcd, K, hK0, hK⟩ := zlg_flow_bound hα hf (zlgPhi_spec hα hf).2 (le_refl (1 : ℕ))
    refine ⟨K, hK0, fun s hs => ?_⟩
    have e : D.Φ 0 s = zlgPhi hα hf 0 s := zsb_frame_eq hα hf hΦ hs h0
    rw [e]
    refine ⟨?_, fun z => ?_⟩
    · simpa using hcd s hs
    · rw [← norm_iteratedFDeriv_one]
      exact hK s hs z 1 le_rfl le_rfl
  · -- weight bound for `F^{-p}`
    intro p hp0 hp1
    exact zsp1_weight (T := T) (F := F) (fun N hN t ht => H.meas N t ht)
      (fun N hN t ht z => (H.trans N hN).positive t ht z) H.decay p hp0 hp1

end RieszChaos.ProofsB

