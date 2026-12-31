module
public import RieszChaos.ProofsB.Cut.MixShiftMeas
public import RieszChaos.ProofsB.Cut.MixDAField
public import RieszChaos.ProofsB.Mid.MidE2DAMeas
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
theorem cut_DA_partial_meas {A : Phase → Phase → Pos} (hA : Continuous (Function.uncurry A)) :
    Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => A (q.1.1,v) q.2) q.1.2) ∧
    Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => A q.1 (q.2.1,v)) q.2.2) := by
  let G (z : Pos × Phase) (v : Pos) := A (z.1,v) z.2
  let F (z : Phase × Pos) (v : Pos) := A z.1 (z.2,v)
  have hG : Continuous (Function.uncurry G) :=
    hA.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd :
      Continuous (fun q : (Pos × Phase) × Pos => ((q.1.1,q.2),q.1.2)))
  have hF : Continuous (Function.uncurry F) :=
    hA.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd) :
      Continuous (fun q : (Phase × Pos) × Pos => (q.1.1,(q.1.2,q.2))))
  exact ⟨
    (measurable_fderiv_with_param ℝ hG).comp
      ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd :
        Measurable (fun q : Phase × Phase => ((q.1.1,q.2),q.1.2))),
    (measurable_fderiv_with_param ℝ hF).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd :
        Measurable (fun q : Phase × Phase => ((q.1,q.2.1),q.2.2)))⟩

set_option maxHeartbeats 650000 in
theorem cut_DA_impulse_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {c B ν L s : ℝ} (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν) (hL : 0 ≤ L) (hL1 : L ≤ 1)
    (hs : s ∈ Icc 0 D.T) :
    let A := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
    Measurable (Function.uncurry A) ∧
    Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => A (q.1.1,v) q.2) q.1.2) ∧
    Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => A q.1 (q.2.1,v)) q.2.2) := by
  intro A
  have hA : Continuous (Function.uncurry A) := by
    dsimp only [A]
    rw [← cut_mix_A_eq D hm hN hc hcB hν hL hL1 hs]
    let Q := midAClamped D.α D.T D.χ c B ν L (D.F N) D.flow.Φ
    have h : ContinuousOn (fun p : ℝ × Phase × Phase => Q p.1 p.2.1 p.2.2)
        (profileTimeInterval D.T ×ˢ (univ : Set (Phase × Phase))) :=
      (cut_sub_mix_A_smooth D (cut_path_flow_all D) hm hN hc hcB hν L).continuousOn
    let e (p : Phase × Phase) : ℝ × Phase × Phase := (s,p)
    have he : Continuous e := continuous_const.prodMk continuous_id
    have hs' : ∀ p, e p ∈ profileTimeInterval D.T ×ˢ (univ : Set (Phase × Phase)) :=
      fun p => ⟨profileTimeInterval_subset hs,mem_univ _⟩
    change Continuous (Function.uncurry (Q s))
    have H : Continuous ((fun p : ℝ × Phase × Phase => Q p.1 p.2.1 p.2.2) ∘ e) :=
      h.comp_continuous he hs'
    exact H
  exact ⟨hA.measurable,(cut_DA_partial_meas hA).1,(cut_DA_partial_meas hA).2⟩

theorem cut_DA_discrepancy_meas (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Icc 0 D.T) (i : Fin N) :
    Measurable (fun Z : Config N => rieszAcceleration D.α Z i -
      rieszField D.α (D.F N) s (position (Z i))) := by
  have hacc : Measurable (fun Z : Config N=>rieszAcceleration D.α Z i) := by
    unfold rieszAcceleration
    change Measurable ((N:ℝ)⁻¹ • (fun Z : Config N=>∑ j∈Finset.univ.erase i,
      rieszKernel D.α (position (Z i)-position (Z j))))
    apply Measurable.const_smul
    exact Finset.measurable_sum _ (fun j _ => (pr_rieszKernel_measurable D.α).comp
      ((measurable_pi_apply i).fst.sub (measurable_pi_apply j).fst))
  exact hacc.sub ((cut_DA_field_meas D hm hN hs).comp (measurable_pi_apply i).fst)
end RieszChaos.ProofsB
