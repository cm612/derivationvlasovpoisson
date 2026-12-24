module
public import RepulsiveChaos.Restart.Rest.Primitive.BadTime
public import RepulsiveChaos.Step.Rest.StepTransfer

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- IP4-5, with confidence constants chosen independently of the deletion
budget so the endgame can use the common list from restart_step_test. -/
theorem steps_bad_time_transfer_uniform (δ σ T pad Cdata cdata B a' : ℝ) (meshPower : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) (ha' : B+4+meshPower < a') :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (Cdel γ : ℝ) (Kdel : ℕ), ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
      (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧ ab.2-ab.1 ≤ stepLength tuning N) →
      (∀ a ∈ Icc 0 T, ∀ u ∈ Icc 0 T, productLaw f a N {Z' | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))} ≤ ENNReal.ofReal (Real.exp (-a'*likelihoodScale δ N))) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
        volume {u ∈ Icc ab.1 ab.2 | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u ab.1 (particleFlow δ σ ab.1 Z i))} ≤
          ENNReal.ofReal (stepLength tuning N*Real.exp (-likelihoodScale δ N)) := by
  obtain ⟨C,c,hC,hc,Nt,hTr⟩ := transferred_tests δ σ T pad Cdata cdata B (a'-1) meshPower hδ hδ' hσ (by linarith) hB (by linarith [show 0≤(meshPower:ℝ) by positivity])
  refine ⟨C,c,hC,hc,?_⟩
  intro Cdel γ Kdel
  obtain ⟨Nb,hBad⟩ := bad_time_markov_uniform δ σ T pad Cdata cdata a' Cdel γ Kdel χ hχ hδ hδ' hσ hσ'
  refine ⟨max Nt Nb,?_⟩
  intro f hf φ hφ N hN hN2 steps hcard htimes hprob
  let times := steps.image Prod.fst
  let ℓ := stepLength tuning N
  let p := likelihoodScale δ N
  have hℓ : 0≤ℓ := mul_nonneg ht.2.2.1.le (mul_nonneg ht.1.le (spacingD_pos (by omega : 0<N)).le)
  have htimes' (t : ℝ) (ht' : t∈times) : t∈Icc 0 T := by
    obtain ⟨ab,hab,rfl⟩ := Finset.mem_image.mp ht'
    exact (htimes ab hab).1
  let Bad := fun a : ℝ=>{Z' : Config N | ENNReal.ofReal (ℓ*Real.exp (-p)) <
    volume {u∈Icc a (min T (a+ℓ)) | ¬goodB δ σ χ f φ γ Cdel Kdel u (fun i=>φ u a (Z' i))}}
  have hBTest (a : ℝ) (ha : a∈Icc 0 T) : MeasurableSet (Bad a) ∧
      productLaw f a N (Bad a)≤ENNReal.ofReal (Real.exp (-(a'-1)*p)) :=
    hBad f hf φ hφ N (by omega) hN2 ℓ hℓ a ha (hprob a ha)
  let A : Set (ℝ × Config N) := ⋃ t∈times,({t}:Set ℝ) ×ˢ Bad t
  have hA : MeasurableSet A :=
    times.measurableSet_biUnion fun t ht=>(measurableSet_singleton t).prod (hBTest t (htimes' t ht)).1
  have hAp (t : ℝ) (ht : t∈Icc 0 T) : productLaw f t N {Z | (t,Z)∈A}≤ENNReal.ofReal (Real.exp (-(a'-1)*p)) := by
    by_cases h : t∈times
    · have he : {Z : Config N | (t,Z)∈A}=Bad t := by
        ext Z;simp only [A,mem_setOf_eq,mem_iUnion,mem_prod,mem_singleton_iff]
        constructor
        · rintro ⟨u,hu,rfl,huZ⟩;exact huZ
        · intro hZ;exact ⟨t,h,rfl,hZ⟩
      rw [he];exact (hBTest t ht).2
    · have he : {Z : Config N | (t,Z)∈A}=∅ := by
        ext Z;simp only [A,mem_setOf_eq,mem_iUnion,mem_prod,mem_singleton_iff,mem_empty_iff_false]
        constructor
        · rintro ⟨u,hu,rfl,_⟩;exact h hu
        · exact False.elim
      rw [he,measure_empty];positivity
  obtain ⟨G,hG,hOut⟩ := hTr f hf N (by omega) hN2 times htimes'
    ((Finset.card_image_le).trans hcard) A hA hAp
  refine ⟨G∩goodInitial δ σ,StepRest.sampleGood_inter_goodInitial (by omega) hσ (by linarith) hf hG,
    fun Z hZ=>hZ.2,?_⟩
  intro Z hZ ab hab htime
  have hbad := (hOut Z hZ.1).1 ab.1 (Finset.mem_image.mpr ⟨ab,hab,rfl⟩) ((htimes ab hab).2.1.1.trans htime)
  have hn : particleFlow δ σ ab.1 Z∉Bad ab.1 := by
    intro hZ'
    exact hbad (mem_iUnion.mpr ⟨ab.1,mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨ab,hab,rfl⟩,rfl,hZ'⟩⟩)
  have hle : ab.2≤min T (ab.1+ℓ) := le_min (htimes ab hab).2.1.2 (by linarith [(htimes ab hab).2.2])
  change ¬ ENNReal.ofReal (ℓ*Real.exp (-p))<volume {u∈Icc ab.1 (min T (ab.1+ℓ)) | ¬goodB δ σ χ f φ γ Cdel Kdel u (fun i=>φ u ab.1 (particleFlow δ σ ab.1 Z i))} at hn
  exact (measure_mono (show {u∈Icc ab.1 ab.2 | ¬goodB δ σ χ f φ γ Cdel Kdel u (fun i=>φ u ab.1 (particleFlow δ σ ab.1 Z i))}⊆
      {u∈Icc ab.1 (min T (ab.1+ℓ)) | ¬goodB δ σ χ f φ γ Cdel Kdel u (fun i=>φ u ab.1 (particleFlow δ σ ab.1 Z i))} from
      fun u hu=>⟨⟨hu.1.1,hu.1.2.trans hle⟩,hu.2⟩)).trans (le_of_not_gt hn)

theorem steps_bad_time_transfer (δ σ T pad Cdata cdata B a' Cdel γ : ℝ) (Kdel : ℕ) (meshPower : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hB : 0 < B) (ha' : B+4+meshPower < a') :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower → (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧ ab.2-ab.1 ≤ stepLength tuning N) →
      (∀ a ∈ Icc 0 T, ∀ u ∈ Icc 0 T, productLaw f a N {Z' | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))} ≤ ENNReal.ofReal (Real.exp (-a'*likelihoodScale δ N))) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
        volume {u ∈ Icc ab.1 ab.2 | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u ab.1 (particleFlow δ σ ab.1 Z i))} ≤
          ENNReal.ofReal (stepLength tuning N*Real.exp (-likelihoodScale δ N)) := by
  obtain ⟨C,c,hC,hc,h⟩ := steps_bad_time_transfer_uniform δ σ T pad Cdata cdata B a' meshPower χ hχ tuning ht hδ hδ' hσ hσ' hB ha'
  exact ⟨C,c,hC,hc,h Cdel γ Kdel⟩

end RepulsiveChaos.RestartRest
