module

public import RieszChaos.ProofsB.ZeroSub.ZsbFrame
public import RieszChaos.ProofsB.ZeroSub.ZsbCut

/-! # The two-time frame maps the mixture law at s to the mixture law at t -/
@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
  {g : Phase → ℝ}

theorem zsb_volume (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    MeasurePreserving (Φ t s) (volume : Measure Phase) volume := by
  rw [zsb_frame_eq hα hf hΦ hs ht]
  exact FlatM4.pr_flow_measurePreserving hα hf (zlgPhi_spec hα hf).2 _ _

theorem zsb_two_time (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (g : Phase → ℝ) (η : ℝ)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) (z : Phase) :
    zlgF hα hf g η t (Φ t s z) = zlgF hα hf g η s z := by
  have h0 := FlatM4.pr_zero_mem_interval hf
  have h := zsb_row_eq hα hf hΦ g η ht (Φ 0 s z)
  rw [hΦ.composition t ht 0 h0 s hs, ← zsb_row_eq hα hf hΦ g η hs,
    hΦ.inverse hs h0] at h
  exact h

theorem zsb_push (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) (hg : ZlgEnvelope f g) (N : ℕ)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    MeasurePreserving (Φ t s) (vlasovMeasure (zsbF hα hf g N) s)
      (vlasovMeasure (zsbF hα hf g N) t) :=
  FlatM4.pr_mp_withDensity (zsb_volume hα hf hΦ hs ht)
    ((zsb_family hα hf hg).meas N t ht).ennreal_ofReal
    (fun z => (zsb_two_time hα hf hΦ g (zovEta N) hs ht z).symm)

#print axioms zsb_volume
#print axioms zsb_two_time
#print axioms zsb_push

end RieszChaos.ProofsB
