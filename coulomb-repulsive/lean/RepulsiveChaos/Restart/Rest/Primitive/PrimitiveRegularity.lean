module
public import RepulsiveChaos.Restart.Rest.Canonical.NearBasic
public import RepulsiveChaos.Restart.Shell.TinyBall
public import RepulsiveChaos.Likelihood.Outer.ExteriorPrimitive
public import RepulsiveChaos.Step.Rest.ReferenceBadLength

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical

/-- IP4-1: the transported primitives are jointly continuous after time
clamping. The paper and all consumers only evaluate them on [0,T].
The raw functions outside the padded window have no regularity assumption. -/
theorem primitiveB_measurable_clamped (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hσ : 0<σ) (hσ' : σ<δ/2) :
    ∃ N₀ : ℕ,∀ f : ℝ→Phase→ℝ,RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ→ℝ→Phase→Phase,TransportsReference T pad f φ →
    ∀ N≥N₀,2≤N →
    Continuous (fun q : ℝ × Phase × Phase=>primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) (tpClamp T q.1) q.2.1 q.2.2) ∧
    Continuous (fun q : ℝ × Phase × Phase=>primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) (tpClamp T q.1) q.2.1 q.2.2) := by
  by_cases hp : 0<pad
  swap
  · exact ⟨0,fun f hf=>(hp hf.pad_pos).elim⟩
  obtain ⟨N₀,hwin⟩ := avgTau_window δ T pad 1 hδ hδ' hp one_pos
  refine ⟨N₀,?_⟩
  intro f hf φ hφ N hN hN2
  obtain ⟨hc,ho,M,hM,hb⟩ := nearForce_properties δ σ χ hχ N (by omega) hδ hσ (by linarith)
  exact outer_primitive_joint hf hφ hc ho hM hb (by unfold avgTau;positivity)
    (fun t ht=>((hwin N hN).2.2 t ht).2.1) N

/-- IP4-2 for the entire padded reference window. -/
theorem shifted_array_law (T pad Cdata cdata : ℝ) (f : ℝ → Phase → ℝ) (hf : RepulsiveData T pad Cdata cdata f) (φ : ℝ → ℝ → Phase → Phase) (hφ : TransportsReference T pad f φ)
    (N : ℕ) (a u : ℝ) (ha : a ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) :
    (productLaw f a N).map (fun Y : Config N => fun i => φ u a (Y i)) = productLaw f u N := by
  have hc : Continuous (φ u a) := continuousOn_univ.mp
    (hφ.1.joint_continuous.comp ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
      (fun z _=>⟨hu,ha,mem_univ z⟩))
  have hmap := hφ.2 a ha u hu
  haveI : IsProbabilityMeasure (markLaw f u) := (markLaw_facts hf u hu).1
  have hSigma : ∀ i : Fin N, SigmaFinite ((markLaw f a).map (φ u a)) := fun _=>by rw [hmap];infer_instance
  change (Measure.pi fun _ : Fin N=>markLaw f a).map (fun Z i=>φ u a (Z i))=Measure.pi (fun _ : Fin N=>markLaw f u)
  rw [Measure.pi_map_pi (hμ:=hSigma) (fun _=>hc.measurable.aemeasurable)]
  simp_rw [hmap]

/-- Compose any jointly continuous pair observable with two continuous
paths. Keeping the observable abstract prevents unfolding the entire
centred score during elaboration. -/
theorem pair_observable_along {a b : ℝ} (W : Set ℝ)
    (U : ℝ→Phase→Phase→ℝ) (hU : ContinuousOn (fun q : ℝ × Phase × Phase=>U q.1 q.2.1 q.2.2) (W ×ˢ (univ ×ˢ univ)))
    (X Y : ℝ→Phase) (hX : ContinuousOn X (Icc a b)) (hY : ContinuousOn Y (Icc a b))
    (hW : Icc a b⊆W) : ContinuousOn (fun u=>U u (X u) (Y u)) (Icc a b) := by
  have hmap : ContinuousOn (fun u : ℝ=>(u,X u,Y u)) (Icc a b) := continuousOn_id.prodMk (hX.prodMk hY)
  exact hU.comp hmap (fun u hu=>⟨hW hu,mem_univ _,mem_univ _⟩)

/-- Joint continuity of the two-mark near score restricted to the physical window. -/
theorem near_score_continuousOn (δ σ T pad Cdata cdata : ℝ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (hδ : 0<δ) (hσ : 0<σ) (hσ1 : σ<1) (N : ℕ) (hN : 1≤N)
    (f : ℝ→Phase→ℝ) (hf : RepulsiveData T pad Cdata cdata f) :
    ContinuousOn (fun q : ℝ × Phase × Phase=>centredScore f (nearForce χ δ σ N) q.1 q.2.1 q.2.2)
      (Icc 0 T ×ˢ (univ ×ˢ univ)) := by
  obtain ⟨hc,ho,M,hM,hb⟩ := nearForce_properties δ σ χ hχ N hN hδ hσ hσ1
  exact (tp_centredScore_jointCont hf hc ho hb hM).mono (fun q hq=>⟨stop_padded hf hq.1,hq.2⟩)

end RepulsiveChaos.RestartRest
