module
public import RepulsiveChaos.Step.Rest.ReferenceJointBadLength

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Transfer small exceptional-time sets on both reference arrays, even
though different steps have different launch nodes and different tests. -/
theorem reference_step_joint_bad_time_transfer (δ σ T pad Cd cd B : ℝ)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hσ : 0<σ) (hσ' : σ<1) (hB : 0<B)
    (tuning : StepTuning) (htuning : tuning.Valid) (meshPower : ℕ) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cd cd f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀≤N → 2≤N → ∀ steps : Finset (ℝ × ℝ), steps.card≤N^meshPower → StepData tuning T N steps →
      ∀ Bad : Set (ℝ × Config N), MeasurableSet Bad →
      (∀ t∈Icc 0 T, productLaw f t N {Z | (t,Z)∈Bad}≤ENNReal.ofReal (Real.exp (-(B+4)*likelihoodScale δ N))) →
      ∃ G : Set (Config N), SampleGood δ 1 2 (productLaw f 0 N) G ∧
        ∀ Z∈G,∀ ab∈steps,ab.2≤stopTime δ σ T B f Z → ∀ back : Bool,
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          volume {t∈Icc s.a s.b | (t,refStep s back t)∈Bad}≤ENNReal.ofReal (Real.exp (-likelihoodScale δ N)) := by
  obtain ⟨N₀,hN₀⟩ := stop_grid_absorb δ hδ' meshPower
  refine ⟨N₀,?_⟩
  intro f hf φ hφ N hN hN2 steps hcard hdata Bad hBad hprob
  let p := likelihoodScale δ N
  have hp : 0≤p := by unfold p likelihoodScale;positivity
  let pairs := steps.product (Finset.univ : Finset Bool)
  let launch := fun q : (ℝ × ℝ) × Bool => if q.2 then q.1.2 else q.1.1
  let A := fun q : (ℝ × ℝ) × Bool => {Z : Config N |
    ENNReal.ofReal (Real.exp (-p)) < referenceJointBadLength φ T (launch q) q.1.1 q.1.2 Bad Z}
  let F := fun q : (ℝ × ℝ) × Bool => {Z : Config N |
    launch q≤stopTime δ σ T B f Z ∧ particleFlow δ σ (launch q) Z∈A q}
  have hN1 : 1≤N := by omega
  have hstop := stopTime_facts δ σ T pad Cd cd B hδ hδ' hσ hσ' hB hf N hN1
  have hflow := particleFlow_facts (δ:=δ) hN1 hσ hσ'
  have hlaunch (q : (ℝ × ℝ) × Bool) (hq : q∈pairs) : launch q∈Icc 0 T := by
    have h := hdata q.1 (Finset.mem_product.mp hq).1
    unfold launch
    split_ifs
    · exact ⟨h.1.1.trans h.2.1.1,h.2.1.2⟩
    · exact h.1
  have hTest (q : (ℝ × ℝ) × Bool) (hq : q∈pairs) :=
    referenceJointBadLength_test hf hφ N q.1.1 q.1.2 (launch q) (B+4) p
      (hdata q.1 (Finset.mem_product.mp hq).1).1
      (hdata q.1 (Finset.mem_product.mp hq).1).2.1 (hlaunch q hq) Bad hBad hprob
  have hAm (q : (ℝ × ℝ) × Bool) (hq : q∈pairs) : MeasurableSet (A q) :=
    measurableSet_lt measurable_const (hTest q hq).1
  have hFm (q : (ℝ × ℝ) × Bool) (hq : q∈pairs) : MeasurableSet (F q) :=
    (measurableSet_le measurable_const hstop.1).inter ((hflow.1.comp (measurable_const.prodMk measurable_id)) (hAm q hq))
  have hFprob (q : (ℝ × ℝ) × Bool) (hq : q∈pairs) :
      productLaw f 0 N (F q)≤ENNReal.ofReal (Real.exp (-2*p)) := by
    have hd := hdata q.1 (Finset.mem_product.mp hq).1
    have hD : 0<spacingD N := spacingD_pos (by omega)
    have hlen : q.1.2-q.1.1≤1 := by
      exact hd.2.2.trans (by
        unfold stepLength stepSide
        have h₁ := mul_le_mul_of_nonneg_right htuning.2.2.2.1 (mul_nonneg htuning.1.le hD.le)
        have h₂ := mul_le_mul_of_nonneg_right htuning.2.1 hD.le
        linarith [spacingD_le_one N hN1])
    have hlen0 : 0≤q.1.2-q.1.1 := sub_nonneg.mpr hd.2.1.1
    calc
      _ ≤ ENNReal.ofReal (Real.exp (B*p))*productLaw f (launch q) N (A q) :=
        likelihood_transfer hδ hδ' hσ hσ' hB hf hN1 (hlaunch q hq) _ (hAm q hq)
      _ ≤ ENNReal.ofReal (Real.exp (B*p))*ENNReal.ofReal ((q.1.2-q.1.1)*Real.exp (-(B+4-1)*p)) := by
        gcongr; exact (hTest q hq).2
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_left_comm,← Real.exp_add]
        refine (mul_le_of_le_one_left (Real.exp_pos _).le hlen).trans ?_
        exact Real.exp_le_exp.mpr (by nlinarith)
  let E := ⋃ q∈pairs,F q
  have hEm : MeasurableSet E := MeasurableSet.biUnion pairs.countable_toSet hFm
  have hEp : productLaw f 0 N E≤ENNReal.ofReal (2*Real.exp (-p)) := by
    calc
      _ ≤ ∑ q∈pairs,productLaw f 0 N (F q) := measure_biUnion_finset_le _ _
      _ ≤ ∑ q∈pairs,ENNReal.ofReal (Real.exp (-2*p)) :=
        Finset.sum_le_sum fun q hq => hFprob q hq
      _ = (pairs.card:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-2*p)) := by simp [nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (2*(N:ℝ)^meshPower*Real.exp (-2*p)) := by
        have hpc : pairs.card≤2*N^meshPower := by
          change (steps ×ˢ (Finset.univ : Finset Bool)).card≤2*N^meshPower;rw [Finset.card_product,Finset.card_univ,Fintype.card_bool]
          omega
        rw [ENNReal.ofReal_mul (by positivity : 0≤2*(N:ℝ)^meshPower)]
        gcongr
        exact_mod_cast hpc
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [show -2*p= -p + -p by ring,Real.exp_add]
        nlinarith [mul_le_mul_of_nonneg_right (hN₀ N hN) (Real.exp_pos (-p)).le]
  refine ⟨Eᶜ,⟨hEm.compl,by simpa [compl_compl,one_mul] using hEp⟩,?_⟩
  intro Z hZ ab hab hs back
  let q := (ab,back)
  have hq : q∈pairs := Finset.mem_product.mpr ⟨hab,Finset.mem_univ _⟩
  have hla : launch q≤stopTime δ σ T B f Z := by
    unfold launch q
    split_ifs
    · exact hs
    · exact (hdata ab hab).2.1.1.trans hs
  have hnot : Z∉F q := fun h => hZ (mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hq,h⟩⟩)
  have hbad : referenceJointBadLength φ T (launch q) ab.1 ab.2 Bad
      (particleFlow δ σ (launch q) Z)≤ENNReal.ofReal (Real.exp (-p)) :=
    le_of_not_gt fun h => hnot ⟨hla,h⟩
  have he : {t∈Icc ab.1 ab.2 | (t,fun i => φ (tpClamp T t) (launch q) (particleFlow δ σ (launch q) Z i))∈Bad} =
      {t∈Icc ab.1 ab.2 | (t,fun i => φ t (launch q) (particleFlow δ σ (launch q) Z i))∈Bad} := by
    ext t
    constructor <;> intro ht
    · exact ⟨ht.1,by simpa only [tpClamp_of_mem ⟨(hdata ab hab).1.1.trans ht.1.1,ht.1.2.trans (hdata ab hab).2.1.2⟩] using ht.2⟩
    · exact ⟨ht.1,by simpa only [tpClamp_of_mem ⟨(hdata ab hab).1.1.trans ht.1.1,ht.1.2.trans (hdata ab hab).2.1.2⟩] using ht.2⟩
  unfold referenceJointBadLength at hbad
  rw [he] at hbad
  exact hbad

end RepulsiveChaos.StepRest
