module
public import RepulsiveChaos.Restart.Pure.Good
public import RepulsiveChaos.Step.Rest.ReferenceBadLength
public import RepulsiveChaos.Likelihood.Stop

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- RT5: transfer one event for each orientation and deterministic step,
then absorb the polynomial size of the mesh. This uses the checked
likelihood transfer directly and never conditions on the stopping time. -/
theorem transfer_step_events (δ σ T pad Cdata cdata B c₀ C₀ : ℝ) (meshPower : ℕ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < 1) (hB : 0 < B) (hc₀ : B+3+meshPower < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
    (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T) →
    ∀ (E E' : ℝ × ℝ → Set (Config N)), (∀ ab, MeasurableSet (E ab) ∧ MeasurableSet (E' ab)) →
    (∀ ab ∈ steps, productLaw f ab.2 N (E ab)ᶜ ≤ ENNReal.ofReal (C₀*Real.exp (-c₀*likelihoodScale δ N)) ∧
      productLaw f ab.2 N (E' ab)ᶜ ≤ ENNReal.ofReal (C₀*Real.exp (-c₀*likelihoodScale δ N))) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ ∀ Z ∈ G, ∀ ab ∈ steps,
      ab.2 ≤ stopTime δ σ T B f Z →
        (fun i => φ ab.2 ab.1 (particleFlow δ σ ab.1 Z i)) ∈ E ab ∧ particleFlow δ σ ab.2 Z ∈ E' ab := by
  let C := 2*(|C₀|+1)
  have hC : 0<C := by unfold C;positivity
  obtain ⟨N₀,hN₀⟩ := sampleGood_inter δ 2 C 1 meshPower hδ hδ' hC (by norm_num) (by norm_num)
  refine ⟨C,1,hC,by norm_num,N₀,?_⟩
  intro f hf φ hφ N hN hN2 steps hcard htimes E E' hEm hprob
  let p := likelihoodScale δ N
  have hp : 0≤p := by unfold p likelihoodScale;positivity
  let μ := productLaw f 0 N
  let A := fun ab : ℝ × ℝ => {Z : Config N | ab.1≤stopTime δ σ T B f Z ∧
    (fun i => φ ab.2 ab.1 (particleFlow δ σ ab.1 Z i))∉E ab}
  let A' := fun ab : ℝ × ℝ => {Z : Config N | ab.2≤stopTime δ σ T B f Z ∧ particleFlow δ σ ab.2 Z∉E' ab}
  let G := fun ab => (A ab∪A' ab)ᶜ
  have hstop := (stopTime_facts δ σ T pad Cdata cdata B hδ hδ' hσ hσ' hB hf N (by omega)).1
  have hpart (t : ℝ) : Measurable (particleFlow (N:=N) δ σ t) :=
    (particleFlow_facts (δ:=δ) (show 1≤N by omega) hσ hσ').1.comp (measurable_const.prodMk measurable_id)
  have htransfer (t : ℝ) (ht : t∈Icc 0 T) (F : Set (Config N)) (hm : MeasurableSet F)
      (hP : productLaw f t N F≤ENNReal.ofReal (C₀*Real.exp (-c₀*p))) :
      μ {Z | t≤stopTime δ σ T B f Z ∧ particleFlow δ σ t Z∈F}≤ENNReal.ofReal ((|C₀|+1)*Real.exp (-2*p)) := by
    refine (likelihood_transfer hδ hδ' hσ hσ' hB hf (by omega) ht F hm).trans ?_
    have hP' := hP.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (show C₀≤|C₀|+1 by linarith [le_abs_self C₀]) (Real.exp_pos _).le))
    refine (mul_le_mul_right hP' _).trans ?_
    change ENNReal.ofReal (Real.exp (B*p))*ENNReal.ofReal ((|C₀|+1)*Real.exp (-c₀*p))≤_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    rw [show Real.exp (B*p)*((|C₀|+1)*Real.exp (-c₀*p)) = (|C₀|+1)*(Real.exp (B*p)*Real.exp (-c₀*p)) by ring,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right (show B+2≤c₀ by linarith [show 0≤(meshPower:ℝ) by positivity]) hp]
  have hgood (ab : ℝ × ℝ) (hab : ab∈steps) : SampleGood δ 2 C μ (G ab) := by
    obtain ⟨ha,hb⟩ := htimes ab hab
    have hb' : ab.2∈Icc 0 T := ⟨ha.1.trans hb.1,hb.2⟩
    let F := (fun (Z : Config N) i => φ ab.2 ab.1 (Z i)) ⁻¹' (E ab)ᶜ
    have hmap := StepRest.reference_product_transport hf hφ N ab.1 ab.2 ha hb'
    have hFm : MeasurableSet F := hmap.measurable (hEm ab).1.compl
    have hFP : productLaw f ab.1 N F≤ENNReal.ofReal (C₀*Real.exp (-c₀*p)) := by
      rw [show productLaw f ab.1 N F=productLaw f ab.2 N (E ab)ᶜ from hmap.measure_preimage (hEm ab).1.compl.nullMeasurableSet]
      exact (hprob ab hab).1
    have hAm : MeasurableSet (A ab) :=
      (measurableSet_le measurable_const hstop).inter ((hmap.measurable.comp (hpart ab.1)) (hEm ab).1.compl)
    have hA'm : MeasurableSet (A' ab) :=
      (measurableSet_le measurable_const hstop).inter ((hpart ab.2) (hEm ab).2.compl)
    refine ⟨(hAm.union hA'm).compl,?_⟩
    change μ ((A ab∪A' ab)ᶜ)ᶜ≤_
    rw [compl_compl]
    have h1 := htransfer ab.1 ha F hFm hFP
    have h2 := htransfer ab.2 hb' (E' ab)ᶜ (hEm ab).2.compl (hprob ab hab).2
    refine (measure_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold C
    change _≤2*(|C₀|+1)*Real.exp (-2*p)
    ring_nf; exact le_rfl
  let G' := ⋂ ab∈steps,G ab
  refine ⟨G',hN₀ N hN μ steps G hcard hgood,?_⟩
  intro Z hZ ab hab htime
  have hmem : Z∈G ab := mem_iInter.mp (mem_iInter.mp hZ ab) hab
  have hnotA : Z∉A ab := fun h=>hmem (Or.inl h)
  have hnotA' : Z∉A' ab := fun h=>hmem (Or.inr h)
  have hat := (htimes ab hab).2.1.trans htime
  exact ⟨by by_contra! h;exact hnotA ⟨hat,h⟩,by by_contra! h;exact hnotA' ⟨htime,h⟩⟩

end RepulsiveChaos.RestartRest
