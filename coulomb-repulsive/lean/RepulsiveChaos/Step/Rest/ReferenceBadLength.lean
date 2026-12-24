module
public import RepulsiveChaos.Step.Rest.StepTransfer

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Reference transport of the finite iid product measure. -/
theorem reference_product_transport {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ) (N : ℕ) (l t : ℝ)
    (hl : l∈Icc 0 T) (ht : t∈Icc 0 T) :
    MeasurePreserving (fun Z : Config N => fun i => φ t l (Z i))
      (productLaw f l N) (productLaw f t N) := by
  have hlP := stop_padded hf hl
  have htP := stop_padded hf ht
  have hc : Continuous (φ t l) := continuousOn_univ.mp
    (hφ.1.joint_continuous.comp
      ((continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn)
      (fun z _ => ⟨htP,hlP,mem_univ z⟩))
  have hmap := hφ.2 l hlP t htP
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t htP).1
  have hSigma : ∀ i : Fin N, SigmaFinite ((markLaw f l).map (φ t l)) := fun i => by rw [hmap];infer_instance
  refine ⟨Measurable.of_eval (fun i => hc.measurable.comp (measurable_pi_apply i)),?_⟩
  change (Measure.pi (fun _ : Fin N => markLaw f l)).map (fun Z i => φ t l (Z i)) =
    Measure.pi (fun _ : Fin N => markLaw f t)
  rw [Measure.pi_map_pi (hμ:=hSigma) (fun _ => hc.measurable.aemeasurable)]
  simp_rw [hmap]

/-- Length of bad times on a reference array launched from a configuration
at l. Clamping t outside the physical time domain guarantees joint
measurability without any assumption outside the padded window. -/
noncomputable def referenceBadLength {N : ℕ} (φ : ℝ → ℝ → Phase → Phase)
    (T l a b : ℝ) (Bad : Set (Config N)) (Z : Config N) : ℝ≥0∞ :=
  volume {t ∈ Icc a b | (fun i => φ (tpClamp T t) l (Z i))∈Bad}

theorem referenceBadLength_test {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : TransportsReference T pad f φ) (N : ℕ) (a b l A p : ℝ)
    (ha : a∈Icc 0 T) (hb : b∈Icc a T) (hl : l∈Icc 0 T)
    (Bad : Set (Config N)) (hBad : MeasurableSet Bad)
    (hprob : ∀ t∈Icc 0 T, productLaw f t N Bad≤ENNReal.ofReal (Real.exp (-A*p))) :
    Measurable (referenceBadLength φ T l a b Bad) ∧
    productLaw f l N {Z | ENNReal.ofReal (Real.exp (-p)) < referenceBadLength φ T l a b Bad Z}≤
      ENNReal.ofReal ((b-a)*Real.exp (-(A-1)*p)) := by
  let μ := productLaw f l N
  haveI : IsProbabilityMeasure (markLaw f l) := (markLaw_facts hf l (stop_padded hf hl)).1
  haveI : IsProbabilityMeasure μ := by change IsProbabilityMeasure (Measure.pi fun _ : Fin N => markLaw f l);infer_instance
  let Γ : ℝ × Config N → Config N := fun q i => φ (tpClamp T q.1) l (q.2 i)
  have hΓ : Measurable Γ := by
    apply Measurable.of_eval
    intro i
    have hg : Continuous (fun q : ℝ × Config N => (tpClamp T q.1,l,q.2 i)) :=
      ((tpClamp_continuous T).comp continuous_fst).prodMk
        (continuous_const.prodMk ((continuous_apply i).comp continuous_snd))
    exact (continuousOn_univ.mp (hφ.1.joint_continuous.comp hg.continuousOn
      (fun q _ => ⟨stop_padded hf (tpClamp_mem hf.T_pos.le q.1),stop_padded hf hl,mem_univ _⟩))).measurable
  let D : Set (ℝ × Config N) := {q | q.1∈Icc a b ∧ Γ q∈Bad}
  have hD : MeasurableSet D := (measurable_fst isClosed_Icc.measurableSet).inter (hΓ hBad)
  let len := referenceBadLength (N:=N) φ T l a b Bad
  have hlen : Measurable len := measurable_measure_prodMk_right hD
  refine ⟨hlen,?_⟩
  have hslice (t : ℝ) (ht : t∈Icc a b) :
      μ ((fun Z => (t,Z)) ⁻¹' D) ≤ ENNReal.ofReal (Real.exp (-A*p)) := by
    have htT : t∈Icc 0 T := ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
    have hmp := reference_product_transport hf hφ N l t hl htT
    have he : (fun Z : Config N => (t,Z)) ⁻¹' D = (fun Z : Config N => fun i => φ t l (Z i)) ⁻¹' Bad := by
      ext Z; simp [D,Γ,ht.1,ht.2,tpClamp_of_mem htT]
    rw [he,hmp.measure_preimage hBad.nullMeasurableSet]
    exact hprob t htT
  have hlenint : ∫⁻ Z,len Z ∂μ≤ENNReal.ofReal ((b-a)*Real.exp (-A*p)) := by
    change (∫⁻ Z,volume ((fun t => (t,Z)) ⁻¹' D) ∂μ)≤_
    rw [← Measure.prod_apply_symm hD,Measure.prod_apply hD]
    have hh (t : ℝ) : μ ((fun Z => (t,Z)) ⁻¹' D)≤(Icc a b).indicator (fun _ => ENNReal.ofReal (Real.exp (-A*p))) t := by
      by_cases ht : t∈Icc a b
      · rw [indicator_of_mem ht];exact hslice t ht
      · rw [indicator_of_notMem ht,show (fun Z : Config N => (t,Z)) ⁻¹' D=∅ by ext Z; exact ⟨fun h => ht h.1,fun h => h.elim⟩,measure_empty]
    refine (lintegral_mono hh).trans_eq ?_
    rw [lintegral_indicator isClosed_Icc.measurableSet,lintegral_const,Measure.restrict_apply_univ,
        Real.volume_Icc,← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm]
  calc
    _ ≤ μ {Z | ENNReal.ofReal (Real.exp (-p)) ≤ len Z} :=
      measure_mono fun Z hZ => (show ENNReal.ofReal (Real.exp (-p)) ≤ len Z from le_of_lt hZ)
    _ ≤ (∫⁻ Z,len Z ∂μ)/ENNReal.ofReal (Real.exp (-p)) :=
      meas_ge_le_lintegral_div hlen.aemeasurable (by positivity) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((b-a)*Real.exp (-A*p))/ENNReal.ofReal (Real.exp (-p)) :=
      ENNReal.div_le_div_right hlenint _
    _ = _ := by
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _),mul_div_assoc,← Real.exp_sub]
      congr 2; ring

end RepulsiveChaos.StepRest
