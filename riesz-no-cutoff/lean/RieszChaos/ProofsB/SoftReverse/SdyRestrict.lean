module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.SoftReverse.SdyMono

/-! # `sdy_restrict`: the dynamics data pass to a shorter interval (prefix `sdy_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

lemma sdy_mem_mono {T T' t : ℝ} (hTT : T' ≤ T) (ht : t ∈ softTimeInterval T') :
    t ∈ softTimeInterval T :=
  ⟨ht.1, ht.2.trans hTT⟩

/-- The data `SdyData C d T` restrict to every `0 < T' ≤ T` with the same constant `C`. -/
theorem sdy_restrict {C d T T' : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (h : SdyData C d T χ g Φ) (hT' : 0 < T') (hTT : T' ≤ T) : SdyData C d T' χ g Φ where
  C_one := h.C_one
  d_pos := h.d_pos
  d_le := h.d_le
  T_pos := hT'
  T_small := le_trans (mul_le_mul_of_nonneg_left hTT (by linarith [h.C_one])) h.T_small
  cutoff := h.cutoff
  ker := h.ker
  ker_deriv := h.ker_deriv
  frame := sun_KernelSoftVlasovFrameOn.sun_mono h.frame hTT
  classical := sdy_classical_mono h.classical hT' hTT
  regularity := sdy_regularity_mono h.regularity hTT
  pos := fun t ht z => h.pos t (sdy_mem_mono hTT ht) z
  prob := fun t ht => h.prob t (sdy_mem_mono hTT ht)
  decay := fun j hj t ht z => h.decay j hj t (sdy_mem_mono hTT ht) z
  field := fun t ht x => h.field t (sdy_mem_mono hTT ht) x
  field_lip := fun t ht x y => h.field_lip t (sdy_mem_mono hTT ht) x y
  score := fun t ht z => h.score t (sdy_mem_mono hTT ht) z
  score_lip := fun t ht z z' => h.score_lip t (sdy_mem_mono hTT ht) z z'
  flow_lip := fun t ht s hs z z' =>
    h.flow_lip t (sdy_mem_mono hTT ht) s (sdy_mem_mono hTT hs) z z'
  taylor := fun t ht s hs z z' =>
    h.taylor t (sdy_mem_mono hTT ht) s (sdy_mem_mono hTT hs) z z'

end RieszChaos.ProofsB
