module
public import RepulsiveChaos.Step.Rest.StepTransfer

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Transfer tests that depend on the entire deterministic step and the
launch direction, simultaneously over the polynomial step family. -/
theorem price_launch_transfer (δ σ T pad Cd cd B : ℝ) (hδ : 0<δ) (hδ' : δ≤1/100)
    (hσ : 0<σ) (hσ' : σ<1) (hB : 0<B) (tuning : StepTuning) (meshPower : ℕ) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cd cd f →
      ∀ N : ℕ, N₀≤N → 2≤N → ∀ steps : Finset (ℝ × ℝ), steps.card≤N^meshPower → StepData tuning T N steps →
      ∀ G : (ℝ × ℝ) → Bool → Set (Config N),
      (∀ ab∈steps,∀ back,MeasurableSet (G ab back)) →
      (∀ ab∈steps,∀ back,
       productLaw f (if back then ab.2 else ab.1) N (G ab back)ᶜ ≤
         ENNReal.ofReal (Real.exp (-(B+3)*likelihoodScale δ N))) →
      ∃ G₀ : Set (Config N), SampleGood δ 1 2 (productLaw f 0 N) G₀ ∧
        ∀ Z∈G₀,∀ ab∈steps,ab.2≤stopTime δ σ T B f Z → ∀ back,
          particleFlow δ σ (if back then ab.2 else ab.1) Z ∈ G ab back := by
  obtain ⟨N₀,hN₀⟩ := stop_grid_absorb δ hδ' meshPower
  refine ⟨N₀,?_⟩
  intro f hf N hN hN2 steps hcard hdata G hGm hGp
  let p := likelihoodScale δ N
  have hp : 0≤p := by unfold p likelihoodScale;positivity
  let pairs := steps.product (Finset.univ : Finset Bool)
  let launch := fun q : (ℝ × ℝ) × Bool => if q.2 then q.1.2 else q.1.1
  let A := fun q : (ℝ × ℝ) × Bool => (G q.1 q.2)ᶜ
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
  have hAm (q : (ℝ × ℝ) × Bool) (hq : q∈pairs) : MeasurableSet (A q) :=
    (hGm q.1 (Finset.mem_product.mp hq).1 q.2).compl
  have hFm (q : (ℝ × ℝ) × Bool) (hq : q∈pairs) : MeasurableSet (F q) :=
    (measurableSet_le measurable_const hstop.1).inter ((hflow.1.comp (measurable_const.prodMk measurable_id)) (hAm q hq))
  have hFprob (q : (ℝ × ℝ) × Bool) (hq : q∈pairs) :
      productLaw f 0 N (F q)≤ENNReal.ofReal (Real.exp (-2*p)) := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (B*p))*productLaw f (launch q) N (A q) :=
        likelihood_transfer hδ hδ' hσ hσ' hB hf hN1 (hlaunch q hq) _ (hAm q hq)
      _ ≤ ENNReal.ofReal (Real.exp (B*p))*ENNReal.ofReal (Real.exp (-(B+3)*p)) := by
        gcongr;exact hGp q.1 (Finset.mem_product.mp hq).1 q.2
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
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
          change (steps ×ˢ (Finset.univ : Finset Bool)).card≤2*N^meshPower
          rw [Finset.card_product,Finset.card_univ,Fintype.card_bool];omega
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
  by_contra hbad
  exact hZ (mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hq,⟨hla,hbad⟩⟩⟩)

end RepulsiveChaos.StepRest
