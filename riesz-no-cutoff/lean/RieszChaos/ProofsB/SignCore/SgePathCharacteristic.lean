module

public import RieszChaos.ProofsB.SignCore.SgePathFieldJets
public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff

namespace RieszChaos.ProofsB

open RieszChaos.Proofs
open RepulsiveChaos.ExampleSplit

lemma sge_field_jet {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f) {m : ℕ} :
    JetH unitW 0 m Pos (fun t x => rieszField α f (flowClamp T t) x) := by
  have hT : 0 < T := hf.hT
  let G : ℝ → Pos → Pos := fun t x => rieszField α f (flowClamp T t) x
  refine jetH_of_iterated (ι := ℝ) (V := Pos) (W := Pos) m ?_ ?_ ?_
  · intro t
    exact zsb_contDiff_rieszField hα hf.schwartz (flowClamp_mem hT t) m
  · intro k hk
    have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
      ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
    apply continuousOn_univ.mp
    exact (sge_path_field_jets hα hf flow k).comp hmap.continuousOn
      (fun p _ => ⟨flowClamp_mem hT p.1, mem_univ _⟩)
  · intro k hk
    obtain ⟨K, hK0, hK⟩ := zsb_exists_rieszFieldIter_bound hα hf.schwartz k
    refine ⟨K, fun t x => hK (flowClamp T t) (flowClamp_mem hT t) x⟩


lemma sge_characteristic_field_jet {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f) {m : ℕ} (hm : 1 ≤ m) :
    JetH unitW 0 m Phase (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) := by
  let G : ℝ → Pos → Pos := fun t x => rieszField α f (flowClamp T t) x
  have hG : JetH unitW 0 m Pos (fun t x => flowClampedRieszField α T f t x) := by
    have h := sge_field_jet (α := α) (T := T) (f := f) hα hf flow (m := m)
    simpa [G, flowClampedRieszField] using h
  let L0 : Phase →L[ℝ] Phase :=
    (ContinuousLinearMap.snd ℝ Pos Pos).prod (0 : Phase →L[ℝ] Pos)
  let in2 : Pos →L[ℝ] Phase :=
    (0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)
  let fstL : Phase →L[ℝ] Pos := ContinuousLinearMap.fst ℝ Pos Pos
  have hGpre : JetH unitW 0 m Pos (fun t (z : Phase) => flowClampedRieszField α T f t z.1) := by
    have h := jet_precomp_affine (β := 0) le_rfl m fstL (0 : Pos) hG
    simpa [fstL] using h
  have hGpost : JetH unitW 0 m Phase (fun t (z : Phase) => in2 (flowClampedRieszField α T f t z.1)) :=
    jet_postcomp m in2 hGpre
  have hlin : JetH unitW 0 m Phase (fun (_ : ℝ) (z : Phase) => L0 z) :=
    jet_linear (W := Phase) (β := 0) le_rfl hm L0
  have hsum := jet_add m hlin hGpost
  have hfeq : (fun (t : ℝ) (z : Phase) => L0 z + in2 (flowClampedRieszField α T f t z.1)) =
      CoulombCutoff.vlasovField (flowClampedRieszField α T f) := by
    funext t z
    rcases z with ⟨x, v⟩
    simp [L0, in2, CoulombCutoff.vlasovField]
  rw [hfeq] at hsum
  exact hsum




/-- Uniform smoothness and joint continuity of the positive-order jets of
the characteristic on the observation interval. -/
theorem sge_path_characteristic_jets {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : SgcPath α T f)
    (flow : IndependentVlasovFlow α T f)
    (hflo : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    (J : ℕ) (hJ : 1 ≤ J) :
    let S := profileTimeInterval T ×ˢ profileTimeInterval T
    CharacteristicHigherRegularity α T f flow.Φ J ∧
      ∀ j ≤ J, Continuous (fun p : S × Phase =>
        iteratedFDeriv ℝ j (flow.Φ p.1.1.1 p.1.1.2) p.2) := by
  let S := profileTimeInterval T ×ˢ profileTimeInterval T
  have hS : Bornology.IsBounded S := Bornology.IsBounded.prod
    (Metric.isBounded_Icc 0 (T + 1)) (Metric.isBounded_Icc 0 (T + 1))
  have hJf := sge_characteristic_field_jet hα hf flow hJ
  have hjets : JetH unitW 0 J Phase (fun p : S => flow.Φ p.1.1 p.1.2) :=
    flow_jet (β := 0) le_rfl zero_le_one hJ hJf hflo S hS
  obtain ⟨hc, ⟨K, hK⟩, hcont, _⟩ := jet_to_contDiff J hjets
  refine ⟨⟨?_, ?_⟩, hcont⟩
  · intro t ht s hs
    exact hc ⟨(t,s),ht,hs⟩
  · intro j hj hjJ
    refine ⟨max K 0, le_max_right _ _, ?_⟩
    intro t ht s hs z
    exact (by simpa only [unitW, mul_one] using hK ⟨(t,s),ht,hs⟩ z j hj hjJ :
      ‖iteratedFDeriv ℝ j (flow.Φ t s) z‖ ≤ K).trans (le_max_left _ _)

#print axioms sge_field_jet
#print axioms sge_characteristic_field_jet
#print axioms sge_path_characteristic_jets

end RieszChaos.ProofsB
