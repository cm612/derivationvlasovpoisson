module
public import RepulsiveChaos.Restart.Rest.Primitive.BGood
public import RepulsiveChaos.Restart.Rest.Step.Transfer

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Clamped jointly measurable set of bad B-test times, restricted to
a physical interval. The time parameter of goodB is clamped only for
measurability of the ambient extension, not on the physical interval. -/
theorem badB_time_set_measurable {N : ℕ} (δ σ T pad Cdata cdata : ℝ) (χ : ℝ→ℝ)
    (f : ℝ→Phase→ℝ) (hf : RepulsiveData T pad Cdata cdata f)
    (φ : ℝ→ℝ→Phase→Phase) (hφ : TransportsReference T pad f φ)
    (γ Cdel : ℝ) (Kdel : ℕ) (a b : ℝ) (ha : a∈Icc 0 T) (hb : b∈Icc a T)
    (hB : Continuous (fun q : ℝ × Phase × Phase=>primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) (tpClamp T q.1) q.2.1 q.2.2)) :
    MeasurableSet {q : ℝ × Config N | q.1∈Icc a b ∧
      ¬ goodB δ σ χ f φ γ Cdel Kdel q.1 (fun i=>φ q.1 a (q.2 i))} := by
  let Γ : ℝ × Config N→Config N := fun q i=>φ (tpClamp T q.1) a (q.2 i)
  have hΓ : Measurable Γ := by
    apply Measurable.of_eval
    intro i
    have hg : Continuous (fun q : ℝ × Config N => (tpClamp T q.1,a,q.2 i)) :=
      ((tpClamp_continuous T).comp continuous_fst).prodMk
        (continuous_const.prodMk ((continuous_apply i).comp continuous_snd))
    exact (continuousOn_univ.mp (hφ.1.joint_continuous.comp hg.continuousOn
      (fun q _=>⟨stop_padded hf (tpClamp_mem hf.T_pos.le q.1),stop_padded hf ha,mem_univ _⟩))).measurable
  have he : {q : ℝ × Config N | q.1∈Icc a b ∧ ¬ goodB δ σ χ f φ γ Cdel Kdel q.1 (fun i=>φ q.1 a (q.2 i))}=
      {q : ℝ × Config N | q.1∈Icc a b} ∩
      (fun q : ℝ × Config N=>(q.1,Γ q)) ⁻¹' {q : ℝ × Config N | goodB δ σ χ f φ γ Cdel Kdel (tpClamp T q.1) q.2}ᶜ := by
    ext q
    by_cases hq : q.1∈Icc a b
    · have ht : q.1∈Icc 0 T := ⟨ha.1.trans hq.1,hq.2.trans hb.2⟩
      simp [hq,Γ,tpClamp_of_mem ht]
    · change (q.1∈Icc a b ∧ _)↔(q.1∈Icc a b ∧ _)
      simp only [hq,false_and]
  rw [he]
  exact (measurable_fst measurableSet_Icc).inter ((measurable_fst.prodMk hΓ) (goodB_clamped_measurable δ σ T χ f φ γ Cdel Kdel hB).compl)

set_option maxHeartbeats 500000 in
/-- IP4-4, Markov for time spent outside the good B-test set. The length
zero case is handled separately; no division by zero in Markov. -/
theorem bad_time_markov_uniform (δ σ T pad Cdata cdata a' Cdel γ : ℝ) (Kdel : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ ℓ : ℝ,0≤ℓ → ∀ a ∈ Icc 0 T,
        (∀ u ∈ Icc 0 T, productLaw f a N {Z' | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))} ≤ ENNReal.ofReal (Real.exp (-a'*likelihoodScale δ N))) →
        MeasurableSet {Z' : Config N | ENNReal.ofReal (ℓ*Real.exp (-likelihoodScale δ N)) <
            volume {u ∈ Icc a (min T (a+ℓ)) | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))}} ∧
        productLaw f a N {Z' : Config N | ENNReal.ofReal (ℓ*Real.exp (-likelihoodScale δ N)) <
            volume {u ∈ Icc a (min T (a+ℓ)) | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))}} ≤
          ENNReal.ofReal (Real.exp (-(a'-1)*likelihoodScale δ N)) := by
  obtain ⟨N₀,hReg⟩ := primitiveB_measurable_clamped δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  refine ⟨N₀,?_⟩
  intro f hf φ hφ N hN hN2 ℓ hℓ a ha hprob
  let b := min T (a+ℓ)
  let μ := productLaw f a N
  let p := likelihoodScale δ N
  have hb : b∈Icc a T := ⟨le_min ha.2 (by linarith),min_le_left _ _⟩
  let D := {q : ℝ × Config N | q.1∈Icc a b ∧ ¬ goodB δ σ χ f φ γ Cdel Kdel q.1 (fun i=>φ q.1 a (q.2 i))}
  have hDm : MeasurableSet D := badB_time_set_measurable δ σ T pad Cdata cdata χ f hf φ hφ γ Cdel Kdel a b ha hb
    (hReg f hf φ hφ N hN hN2).2
  let len := fun Z : Config N=>volume ((fun t=> (t,Z)) ⁻¹' D)
  have hlen : Measurable len := measurable_measure_prodMk_right hDm
  haveI : IsProbabilityMeasure (markLaw f a) := (markLaw_facts hf a (stop_padded hf ha)).1
  haveI : IsProbabilityMeasure μ := by change IsProbabilityMeasure (Measure.pi fun _ : Fin N=>markLaw f a);infer_instance
  have hlen' (Z : Config N) : len Z=volume {u ∈ Icc a b | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i=>φ u a (Z i))} := rfl
  change MeasurableSet {Z' : Config N | ENNReal.ofReal (ℓ*Real.exp (-p))<len Z'} ∧ μ {Z' : Config N | ENNReal.ofReal (ℓ*Real.exp (-p))<len Z'}≤_
  refine ⟨measurableSet_lt measurable_const hlen,?_⟩
  by_cases hℓ0 : ℓ=0
  · have hlen0 (Z : Config N) : len Z=0 := by
      have hbe : b=a := by unfold b;rw [hℓ0,add_zero,min_eq_right ha.2]
      refine le_antisymm ((measure_mono (show (fun t=> (t,Z)) ⁻¹' D⊆Icc a b from fun _ h=>h.1)).trans ?_) bot_le
      rw [hbe,Real.volume_Icc,sub_self,ENNReal.ofReal_zero]
    have he : {Z' : Config N | ENNReal.ofReal (ℓ*Real.exp (-p))<len Z'}=∅ := by ext Z;simp [hlen0,hℓ0]
    rw [he,measure_empty];positivity
  · have hlp : 0<ℓ := lt_of_le_of_ne hℓ (Ne.symm hℓ0)
    have hint : (∫⁻ Z,len Z ∂μ)≤ENNReal.ofReal (ℓ*Real.exp (-a'*p)) := by
      change (∫⁻ Z,volume ((fun t=>(t,Z)) ⁻¹' D) ∂μ)≤_
      rw [← Measure.prod_apply_symm hDm,Measure.prod_apply hDm]
      have hslice (t : ℝ) : μ ((fun Z : Config N=>(t,Z)) ⁻¹' D)≤(Icc a b).indicator (fun _=>ENNReal.ofReal (Real.exp (-a'*p))) t := by
        by_cases ht : t∈Icc a b
        · rw [indicator_of_mem ht]
          have htT : t∈Icc 0 T := ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
          have he : (fun Z : Config N=>(t,Z)) ⁻¹' D={Z' | ¬goodB δ σ χ f φ γ Cdel Kdel t (fun i=>φ t a (Z' i))} := by
            ext Z
            exact ⟨fun h=>h.2,fun h=>⟨ht,h⟩⟩
          rw [he]
          exact hprob t htT
        · rw [indicator_of_notMem ht,show (fun Z : Config N=>(t,Z)) ⁻¹' D=∅ by ext Z;exact ⟨fun h=>ht h.1,fun h=>h.elim⟩,measure_empty]
      refine (lintegral_mono hslice).trans ?_
      rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      apply ENNReal.ofReal_le_ofReal
      have h : b-a≤ℓ := by unfold b;linarith [min_le_right T (a+ℓ)]
      exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by ring)
    calc
      _ ≤ μ {Z | ENNReal.ofReal (ℓ*Real.exp (-p))≤len Z} := measure_mono fun Z hZ=>(show ENNReal.ofReal (ℓ*Real.exp (-p))≤len Z from le_of_lt hZ)
      _ ≤ (∫⁻ Z,len Z ∂μ)/ENNReal.ofReal (ℓ*Real.exp (-p)) :=
        meas_ge_le_lintegral_div hlen.aemeasurable (by positivity) ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (ℓ*Real.exp (-a'*p))/ENNReal.ofReal (ℓ*Real.exp (-p)) := ENNReal.div_le_div_right hint _
      _ = _ := by
        rw [← ENNReal.ofReal_div_of_pos (by positivity : 0<ℓ*Real.exp (-p))]
        congr 1
        rw [show ℓ*Real.exp (-a'*p)/(ℓ*Real.exp (-p))=Real.exp (-a'*p)/Real.exp (-p) by field_simp [hlp.ne']]
        rw [← Real.exp_sub];congr 1;ring

theorem bad_time_markov (δ σ T pad Cdata cdata a' Cdel γ ℓ : ℝ) (Kdel : ℕ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (hℓ : 0 ≤ ℓ) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ a ∈ Icc 0 T,
        (∀ u ∈ Icc 0 T, productLaw f a N {Z' | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))} ≤ ENNReal.ofReal (Real.exp (-a'*likelihoodScale δ N))) →
        MeasurableSet {Z' : Config N | ENNReal.ofReal (ℓ*Real.exp (-likelihoodScale δ N)) <
            volume {u ∈ Icc a (min T (a+ℓ)) | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))}} ∧
        productLaw f a N {Z' : Config N | ENNReal.ofReal (ℓ*Real.exp (-likelihoodScale δ N)) <
            volume {u ∈ Icc a (min T (a+ℓ)) | ¬ goodB δ σ χ f φ γ Cdel Kdel u (fun i => φ u a (Z' i))}} ≤
          ENNReal.ofReal (Real.exp (-(a'-1)*likelihoodScale δ N)):= by
  obtain ⟨N₀,h⟩ := bad_time_markov_uniform δ σ T pad Cdata cdata a' Cdel γ Kdel χ hχ hδ hδ' hσ hσ'
  exact ⟨N₀,fun f hf φ hφ N hN hN2 => h f hf φ hφ N hN hN2 ℓ hℓ⟩

end RepulsiveChaos.RestartRest
