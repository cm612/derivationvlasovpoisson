module
public import ChaosF.Section4.Proofs.BaseLik
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.FrameOuterLayer
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelTime

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical

/-- The time spent in the stopped bad layers is exponentially short,
outside one exceptional set of initial configurations. -/
theorem frame_outer_exceptional {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {E : Env}
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) {N : ℕ} (hN : 2≤N)
    {B C : ℝ} (hB : 0<B) (hC : 0<C)
    (hcount : ((⌈B⌉₊+1:ℕ):ℝ)≤Real.exp (likelihoodScale N))
    (htail : ∀ i : Fin (⌈B⌉₊+1), ∀ t∈Icc 0 E.T,
      productLaw E.f t N {Z | C*((i.val:ℝ)+4)*likelihoodScale N <
        |scoreSumS E.s E.f (fun x=>E.K N x-nearK E χ N x) t Z| }≤
      ENNReal.ofReal (Real.exp (-((i.val:ℝ)+4)*likelihoodScale N))) :
    let p := likelihoodScale N
    let σ := General.stopTime (N:=N) (E.K N) E.f E.T (B*p)
    let L := General.likelihood (N:=N) (E.K N) E.f
    let Q := fun t Z=>scoreSumS E.s E.f (fun x=>E.K N x-nearK E χ N x) t (General.flow (E.K N) t Z)
    ∃ G : Set (Config N), MeasurableSet G ∧
      productLaw E.f 0 N Gᶜ≤ENNReal.ofReal (E.T*Real.exp (-p)) ∧
      ∀ Z∈G, let A := {t | t∈Icc 0 (σ Z) ∧ 4*C*(p+max 0 (L t Z))< |Q t Z| }
        MeasurableSet A ∧ volume A≤ENNReal.ofReal (Real.exp (-p)) := by
  intro p σ L Q
  have hn : 1≤N := by omega
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 0<p := Real.rpow_pos_of_pos hn0 _
  have hK : General.FlowKernel (E.K N) := tested_core_flowKernel E.ζ hE.cut (Real.rpow_pos_of_pos hn0 _)
  have hstop := bl_stop_facts hK (mul_pos hB hp) hE.data hn
  have hsm : Measurable σ := hstop.1
  let cl := RepulsiveChaos.tpClamp E.T
  have hLm : Measurable (fun a : ℝ×Config N=>L (cl a.1) a.2) := frame_likelihood_joint hE.data hK N hn
  have hQm : Measurable (fun a : ℝ×Config N=>Q (cl a.1) a.2) := (frame_outer_score_paths hχ hE N hN).1
  let D : Set (ℝ×Config N) := {a | a.1∈Icc 0 E.T ∧ a.1≤σ a.2 ∧
    4*C*(p+max 0 (L (cl a.1) a.2))< |Q (cl a.1) a.2| }
  have hDm : MeasurableSet D := by
    exact (measurable_fst measurableSet_Icc).inter
      ((measurableSet_le measurable_fst (hsm.comp measurable_snd)).inter
        (measurableSet_lt (measurable_const.mul (measurable_const.add (measurable_const.max hLm))) hQm.abs))
  have hDs : D⊆Icc 0 E.T ×ˢ (Set.univ : Set (Config N)) := fun a ha=>⟨ha.1,mem_univ _⟩
  have hprob (t : ℝ) (ht : t∈Icc 0 E.T) :
      productLaw E.f 0 N (Prod.mk t ⁻¹' D)≤ENNReal.ofReal (Real.exp (-2*p)) := by
    have hs : Prod.mk t ⁻¹' D ⊆ {Z | L t Z≤B*p ∧ 4*C*(p+max 0 (L t Z))< |Q t Z| } := by
      intro Z hZ
      have hZ' : t∈Icc 0 E.T ∧ t≤σ Z ∧ 4*C*(p+max 0 (L (cl t) Z))< |Q (cl t) Z| := hZ
      have he : cl t=t := RepulsiveChaos.tpClamp_of_mem ht
      rw [he] at hZ'
      exact ⟨hstop.2.2.1 Z t ⟨ht.1,hZ'.2.1⟩,hZ'.2.2⟩
    exact (measure_mono hs).trans (frame_layer_union hK hE.data hn ht hB hp hC hcount
      (scoreSumS E.s E.f (fun x=>E.K N x-nearK E χ N x) t) (fun i=>htail i t ht))
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f 0) :=
    (dns_markLaw_facts hE.data.toDensData 0
      (dns_stop_padded hE.data.toDensData ⟨le_rfl,hE.data.T_pos.le⟩)).1
  haveI : IsProbabilityMeasure (productLaw E.f 0 N) := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin N=>RepulsiveChaos.markLaw E.f 0))
    infer_instance
  obtain ⟨G,hG,hbad,hlen⟩ := RepulsiveChaos.outer_exception_length (productLaw E.f 0 N)
    hE.data.T_pos.le D hDm hDs hprob
  refine ⟨G,hG,hbad,fun Z hZ=>?_⟩
  have he : {t | t∈Icc 0 (σ Z) ∧ 4*C*(p+max 0 (L t Z))< |Q t Z| } =
      (fun t=>(t,Z)) ⁻¹' D := by
    ext t
    constructor
    · intro ht
      have htT : t∈Icc 0 E.T := ⟨ht.1.1,ht.1.2.trans (hstop.2.1 Z).2⟩
      change t∈Icc 0 E.T ∧ t≤σ Z ∧ 4*C*(p+max 0 (L (cl t) Z))< |Q (cl t) Z|
      rw [show cl t=t from RepulsiveChaos.tpClamp_of_mem htT]
      exact ⟨htT,ht.1.2,ht.2⟩
    · intro ht
      change t∈Icc 0 E.T ∧ t≤σ Z ∧ 4*C*(p+max 0 (L (cl t) Z))< |Q (cl t) Z| at ht
      rw [show cl t=t from RepulsiveChaos.tpClamp_of_mem ht.1] at ht
      exact ⟨⟨ht.1.1,ht.2.1⟩,ht.2.2⟩
  rw [he]
  exact ⟨(measurable_id.prodMk measurable_const) hDm,hlen Z hZ⟩

end ChaosF.Proofs
