module
public import RepulsiveChaos.Restart.Rest.Canonical.Assembly
public import RepulsiveChaos.Likelihood.Stop

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- Transfer the canonical rows to the actual arrays at the prescribed
mesh times. The canonical list depends only on that array and that time. -/
theorem canonical_mesh_test (δ σ T pad Cdata cdata : ℝ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hσ : 0<σ) (hσ' : σ<δ/2)
    (B : ℝ) (hB : 0<B) (meshPower : ℕ) :
    ∃ Ccan Cprob c γ : ℝ,0<Ccan ∧ 0<Cprob ∧ 0<c ∧ 0<γ ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ→Phase→ℝ,RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ→ℝ→Phase→Phase,TransportsReference T pad f φ →
    ∀ N≥N₀,2≤N → ∃ canon : ℝ→Config N→Finset (Fin N),
    ∀ times : Finset ℝ,times.card≤N^meshPower → (∀ t∈times,t∈Icc 0 T) →
      ∃ G : Set (Config N),SampleGood δ c Cprob (productLaw f 0 N) G ∧
      ∀ Z∈G,∀ t∈times,t≤stopTime δ σ T B f Z →
        ((N-(canon t (particleFlow δ σ t Z)).card:ℕ):ℝ)≤Ccan*logScale N^K*likelihoodScale δ N ∧
        CanonicalRows δ σ χ f φ t (particleFlow δ σ t Z) (canon t (particleFlow δ σ t Z)) γ := by
  let a := B+4
  have ha : 0<a := by unfold a;positivity
  obtain ⟨Cc,γ,hCc,hγ,K,Nc,hCanon⟩ := canonical_primitive_test_assembly δ σ T pad Cdata cdata a 1 0 χ hχ hδ hδ' hσ hσ' ha one_pos
  obtain ⟨Cp,c,hCp,hc,Nt,hTransfer⟩ := transferred_tests δ σ T pad Cdata cdata B a meshPower hδ hδ' hσ (by linarith) hB (by unfold a;linarith)
  refine ⟨Cc,Cp,c,γ,hCc,hCp,hc,hγ,K,max Nc Nt,?_⟩
  intro f hf φ hφ N hN hN2
  obtain ⟨canon,hcm,hC⟩ := hCanon f hf φ hφ N (by omega) hN2
  refine ⟨canon,?_⟩
  intro times hcard htimes
  have hEvt (t : ℝ) : ∃ G : Set (Config N),MeasurableSet G ∧
      (t∈times → SampleGood δ a 1 (productLaw f t N) G ∧
        ∀ Z∈G,((N-(canon t Z).card:ℕ):ℝ)≤Cc*logScale N^K*likelihoodScale δ N ∧
          CanonicalRows δ σ χ f φ t Z (canon t Z) γ) := by
    by_cases ht : t∈times
    swap
    · exact ⟨univ,MeasurableSet.univ,fun h=>(ht h).elim⟩
    obtain ⟨G,hG,hOut⟩ := hC t (htimes t ht)
    exact ⟨G,hG.1,fun _=>⟨hG,fun Z hZ=>⟨(hOut Z hZ).1,(hOut Z hZ).2.1⟩⟩⟩
  choose G hGm hG using hEvt
  let A : Set (ℝ × Config N) := ⋃ t∈times,({t}:Set ℝ) ×ˢ (G t)ᶜ
  have hAm : MeasurableSet A := Finset.measurableSet_biUnion _ fun t _=>(measurableSet_singleton t).prod (hGm t).compl
  have hAp (t : ℝ) (ht : t∈Icc 0 T) :
      productLaw f t N {Z | (t,Z)∈A}≤ENNReal.ofReal (Real.exp (-a*likelihoodScale δ N)) := by
    by_cases h : t∈times
    · have he : {Z : Config N | (t,Z)∈A}=(G t)ᶜ := by
        ext Z;simp only [A,mem_setOf_eq,mem_iUnion,mem_prod,mem_singleton_iff]
        constructor
        · rintro ⟨u,hu,rfl,huZ⟩;exact huZ
        · intro hZ;exact ⟨t,h,rfl,hZ⟩
      rw [he]
      simpa only [one_mul] using (hG t h).1.2
    · have he : {Z : Config N | (t,Z)∈A}=∅ := by
        ext Z;simp only [A,mem_setOf_eq,mem_iUnion,mem_prod,mem_singleton_iff,mem_empty_iff_false]
        constructor
        · rintro ⟨u,hu,rfl,_⟩;exact h hu
        · exact False.elim
      rw [he,measure_empty];positivity
  obtain ⟨H,hH,hOut⟩ := hTransfer f hf N (by omega) hN2 times htimes hcard A hAm hAp
  refine ⟨H,hH,?_⟩
  intro Z hZ t ht hstop
  have hh := (hOut Z hZ).1 t ht hstop
  have hmem : particleFlow δ σ t Z∈G t := by
    by_contra! hnot
    exact hh (mem_iUnion.mpr ⟨t,mem_iUnion.mpr ⟨ht,rfl,hnot⟩⟩)
  exact (hG t ht).2 _ hmem

end RepulsiveChaos.RestartRest
