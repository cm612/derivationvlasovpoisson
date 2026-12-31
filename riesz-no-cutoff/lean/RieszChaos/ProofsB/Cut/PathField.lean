module

public import RieszChaos.ProofsB.SignCore.SglPath
public import RieszChaos.ProofsB.SignCore.SglField
public import RieszChaos.ProofsB.Cut.ChartIndependent

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

theorem cut_path_lipschitz {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : SgcPath α T f) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ K * ‖z - z'‖ := by
  obtain ⟨L,hL0,hL⟩ := hf.field_boundedLipschitz.lipschitz
  refine ⟨max 1 (2 * L), le_max_left _ _, ?_⟩
  intro t ht z z'
  exact Proofs.rk_vlasovField_lipschitz hL0 (fun a b => hL t ht a b) z z'

/-- Recover joint field continuity from the two characteristic maps. -/
theorem cut_path_field_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SgcPath α T f) (flow : IndependentVlasovFlow α T f) :
    ContinuousOn (fun p : ℝ × Pos => rieszField α f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  let I := profileTimeInterval T
  let S := I ×ˢ (univ : Set Phase)
  let U := I ×ˢ (univ : Set Pos)
  let F := fun p : ℝ × Phase => flow.Φ p.1 0 p.2
  let b := fun p : ℝ × Pos => (p.1,((p.2,0) : Phase))
  let r := fun p : ℝ × Pos => (p.1,flow.Φ 0 p.1 (p.2,0))
  have hc := flow.characteristic
  have ht := hf.hT
  have h0 : (0:ℝ) ∈ I := ⟨le_rfl,by linarith⟩
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hS : UniqueDiffOn ℝ S := hI.prod uniqueDiffOn_univ
  have hb : Continuous b := by unfold b; fun_prop
  have hr : ContinuousOn r U := continuousOn_fst.prodMk
    (hc.contDiffOn_backward.continuousOn.comp hb.continuousOn fun _ h => ⟨h.1,mem_univ _⟩)
  have hd : ContinuousOn (fderivWithin ℝ F S) S :=
    hc.contDiffOn.continuousOn_fderivWithin hS (by norm_num)
  have hh : ContinuousOn (fun p => fderivWithin ℝ F S (r p) (1,0)) U :=
    (hd.comp hr (fun _ h => ⟨h.1,mem_univ _⟩)).clm_apply continuousOn_const
  refine hh.snd.congr fun p hp => ?_
  let z := flow.Φ 0 p.1 (p.2,0)
  have hz : r p ∈ S := ⟨hp.1,mem_univ _⟩
  have hF := ((hc.contDiffOn.differentiableOn (by norm_num)) (r p) hz).hasFDerivWithinAt
  have he : HasDerivWithinAt (fun t => (t,z)) (1,0) I p.1 :=
    (hasDerivAt_id' _).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
  have hmaps : MapsTo (fun t => (t,z)) I S := fun _ ht' => ⟨ht',mem_univ _⟩
  have h1 := hF.comp_hasDerivWithinAt p.1 he hmaps
  have heq := ((hc.deriv p.1 hp.1 0 h0 z).derivWithin (hI _ hp.1)).symm.trans
    (h1.derivWithin (hI _ hp.1))
  have hid : flow.Φ p.1 0 z = (p.2,0) := (hc.composition p.1 hp.1 0 h0 p.1 hp.1 _).trans
    (hc.identity _ hp.1 _)
  rw [hid] at heq
  exact congrArg Prod.snd heq

end RieszChaos.ProofsB
