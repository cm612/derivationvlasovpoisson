module
public import RepulsiveChaos.Restart.Rest.Primitive.PrimitiveRegularity
public import RepulsiveChaos.Restart.Rest.Canonical.Assembly
public import RepulsiveChaos.Likelihood.Outer.ExteriorPrimitive

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- IP4: all lists satisfying the prescribed deletion budget have small
B-primitive. This is a finite intersection, not a selected-list event. -/
def goodB {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (γ Cdel : ℝ) (Kdel : ℕ) (u : ℝ) (Y : Config N) : Prop :=
  ∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
    |pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) u) Y| ≤ likelihoodScale δ N*(N:ℝ)^(-γ)

/-- Generic joint continuity for a fixed pair list. -/
theorem pairSum_joint_list {N : ℕ} (S : Finset (Fin N)) (U : ℝ→Phase→Phase→ℝ)
    (hU : Continuous (fun q : ℝ × Phase × Phase=>U q.1 q.2.1 q.2.2)) :
    Continuous (fun q : ℝ × Config N=>pairSum S (U q.1) q.2) := by
  unfold pairSum
  exact continuous_finsetSum _ fun i _=>continuous_finsetSum _ fun j _=>
    hU.comp (show Continuous (fun q : ℝ × Config N=>(q.1,q.2 i,q.2 j)) by fun_prop)

theorem measurable_uniform_pairSum {N : ℕ} (U : ℝ→Phase→Phase→ℝ)
    (hU : Continuous (fun q : ℝ × Phase × Phase=>U q.1 q.2.1 q.2.2))
    (adm : Finset (Fin N)→Prop) (bound : ℝ) :
    MeasurableSet {q : ℝ × Config N | ∀ S,adm S→|pairSum S (U q.1) q.2|≤bound} := by
  let G := fun S : Finset (Fin N)=>{q : ℝ × Config N | adm S→|pairSum S (U q.1) q.2|≤bound}
  have he : {q : ℝ × Config N | ∀ S,adm S→|pairSum S (U q.1) q.2|≤bound}=⋂ S,G S := by ext q;simp [G]
  rw [he]
  apply MeasurableSet.iInter
  intro S
  by_cases h : adm S
  · have hc := pairSum_joint_list S U hU
    simpa [G,h] using (measurableSet_le hc.abs.measurable (measurable_const : Measurable (fun _ : ℝ × Config N=>bound)))
  · simp [G,h]

set_option maxHeartbeats 800000 in
theorem goodB_clamped_measurable {N : ℕ} (δ σ T : ℝ) (χ : ℝ→ℝ) (f : ℝ→Phase→ℝ) (φ : ℝ→ℝ→Phase→Phase)
    (γ Cdel : ℝ) (Kdel : ℕ)
    (hc : Continuous (fun q : ℝ × Phase × Phase=>primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) (tpClamp T q.1) q.2.1 q.2.2)) :
    MeasurableSet {q : ℝ × Config N | goodB δ σ χ f φ γ Cdel Kdel (tpClamp T q.1) q.2} := by
  exact measurable_uniform_pairSum
    (fun t=>primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) (tpClamp T t)) hc
    (fun S=>((N-S.card:ℕ):ℝ)≤Cdel*logScale N^Kdel*likelihoodScale δ N) (likelihoodScale δ N*(N:ℝ)^(-γ))

/-- IP4-3, exact shifted probability, obtained by pulling back the
canonical primitive event; the canonical list is not used to define
the event and no conditional product law is postulated. -/
theorem shifted_bad_prob (δ σ T pad Cdata cdata a' Cdel : ℝ) (Kdel : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha' : 0 < a') (hCdel : 0 < Cdel) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a ∈ Icc 0 T, ∀ u ∈ Icc 0 T,
        productLaw f a N {Z' | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))} ≤ ENNReal.ofReal (Real.exp (-a'*likelihoodScale δ N)) := by
  obtain ⟨C,γ,hC,hγ,K,N₀,hCanon⟩ := canonical_primitive_test_assembly δ σ T pad Cdata cdata a' Cdel Kdel χ hχ hδ hδ' hσ hσ' ha' hCdel
  refine ⟨γ,hγ,N₀,?_⟩
  intro f hf φ hφ N hN hN2 a ha u hu
  obtain ⟨canon,hcm,hTest⟩ := hCanon f hf φ hφ N hN hN2
  obtain ⟨G,hG,hOut⟩ := hTest u hu
  have hsub : {Z' : Config N | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))}⊆
      (fun Z' : Config N=>fun i=>φ u a (Z' i)) ⁻¹' Gᶜ := by
    intro Z hZ
    exact fun hmem => hZ ((hOut _ hmem).2.2)
  refine (measure_mono hsub).trans ?_
  rw [StepRest.reference_product_transport hf hφ N a u ha hu |>.measure_preimage hG.1.compl.nullMeasurableSet]
  simpa only [one_mul] using hG.2

end RepulsiveChaos.RestartRest
