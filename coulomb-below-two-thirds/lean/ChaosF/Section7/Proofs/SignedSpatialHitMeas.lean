module

public import ChaosF.Section7.Proofs.SignedMeasurableTube
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory

/-- The actual hit, not only its occupation-based enlargement, is a
closed relation in the two input marks for a compact time window.
This is useful for positive repeated-source tuple tests. -/
theorem signed_spatial_hit_closed {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s a b r : ℝ} (hs : s∈paddedWindow T pad) (hle : a ≤ b)
    (hab : Icc a b ⊆ paddedWindow T pad) :
    IsClosed {p : Phase × Phase | ∃ t∈Icc a b,
      ‖(φ t s p.1).1-(φ t s p.2).1‖ ≤ r} := by
  let c := fun t : ℝ => max a (min t b)
  have hc (t) : c t∈Icc a b := ⟨le_max_left _ _,max_le hle (min_le_right _ _)⟩
  have he (t) (ht : t∈Icc a b) : c t=t := by unfold c; rw [min_eq_left ht.2,max_eq_right ht.1]
  have hcm : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hφc := visit_flow_continuous_on_clock hφ hs c hcm (fun t => hab (hc t))
  let I := Icc a b
  let U := {p : (Phase × Phase) × I |
      ‖(φ (c p.2.val) s p.1.1).1-(φ (c p.2.val) s p.1.2).1‖ ≤ r}
  have htime : Continuous (fun p : (Phase × Phase) × I => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hX := (hφc.comp (continuous_fst.fst.prodMk htime)).fst
  have hY := (hφc.comp (continuous_fst.snd.prodMk htime)).fst
  have hU : IsClosed U := isClosed_le (hX.sub hY).norm continuous_const
  haveI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  have hF := isClosedMap_fst_of_compactSpace U hU
  convert hF using 1
  ext p
  constructor
  · rintro ⟨t,ht,hHit⟩
    exact ⟨(p,⟨t,ht⟩),by simpa only [U,mem_setOf_eq,he t ht] using hHit,rfl⟩
  · rintro ⟨⟨p',t⟩,hU',rfl⟩
    exact ⟨t.val,t.property,by simpa only [U,mem_setOf_eq,he t.val t.property] using hU'⟩

end ChaosF.S7
