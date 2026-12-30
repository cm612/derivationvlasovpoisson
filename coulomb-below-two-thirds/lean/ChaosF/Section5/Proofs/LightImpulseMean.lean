module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.LightKernelImpulse
public import ChaosF.Section2.Proofs.ImpBias

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset

/-- A bounded measurable path force has a phase impulse bounded
by the nominal horizon times its bound, in either orientation. -/
theorem light_impulse_bound (a b h c : ℝ) (hab : a≤b) (hh : 0<h)
    (hlen : b-a≤h) (hc : 0≤c) (back : Bool) (F : ℝ→Pos)
    (hF : ∀ u∈Icc a b,‖F u‖≤c) :
    ‖impulseVec h (if back then b else a) (if back then a else b) F‖≤h*c := by
  let s := if back then b else a
  let t := if back then a else b
  have hst : uIoc s t⊆Icc a b := by
    have he : uIcc s t=Icc a b := by cases back <;> simp [s,t,uIcc_comm b a,uIcc_of_le hab]
    exact he ▸ Set.uIoc_subset_uIcc
  have hw (u : ℝ) (hu : u∈Icc a b) : |(t-u)/h|≤1 := by
    rw [abs_div,abs_of_pos hh,div_le_one hh]
    apply abs_le.mpr
    cases back <;> simp [t] <;> constructor <;> linarith [hu.1,hu.2]
  have h1 : ‖∫ u in s..t,((t-u)/h) • F u‖≤c*|t-s| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hw u (hst hu)) (norm_nonneg _)).trans
      (by simpa using hF u (hst hu))
  have h2 : ‖∫ u in s..t,F u‖≤c*|t-s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu=>hF u (hst hu))
  have hlen' : |t-s|≤h := by cases back <;> simp [s,t,abs_of_nonneg (sub_nonneg.mpr hab),abs_of_nonpos (sub_nonpos.mpr hab)] <;> linarith
  change ‖impulseVec h s t F‖≤_
  rw [impulseVec,Prod.norm_def]
  exact (max_le h1 h2).trans ((mul_le_mul_of_nonneg_left hlen' hc).trans_eq (by ring))

/-- Integrable, rather than continuous, version of impulse
linearity. Conditional means need only be integrable in time. -/
theorem light_impulse_sum {ι : Type*} (s : Finset ι) (h a b : ℝ) (F : ι→ℝ→Pos)
    (hF : ∀ i∈s,IntervalIntegrable (F i) volume a b)
    (hFw : ∀ i∈s,IntervalIntegrable (fun u=>((b-u)/h) • F i u) volume a b) :
    impulseVec h a b (fun u=>∑ i∈s,F i u)=∑ i∈s,impulseVec h a b (F i) := by
  unfold impulseVec
  rw [show (fun u=>((b-u)/h) • ∑ i∈s,F i u)=fun u=>∑ i∈s,((b-u)/h) • F i u by funext u; rw [smul_sum]]
  rw [intervalIntegral.integral_finsetSum hFw,intervalIntegral.integral_finsetSum hF]
  classical
  clear hF hFw
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [his,←ih]

/-- Conditional integration commutes with the reference impulse,
and its mean field is integrable in time for both components.
Use a clamped time only to justify global measurability and bounds. -/
theorem light_kernel_impulse_mean {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (I : Step N) (ht : I.InTime E.T) (hh : 0<I.h)
    (K : Pos→Pos) (hK : Continuous K) (B : ℝ) (hB : 0≤B) (hcap : ∀ x,‖K x‖≤B)
    (back : Bool) (z : Phase) :
    let μ := RepulsiveChaos.markLaw E.f I.b
    let F := fun u w=>charge N • K ((E.φ u I.b z).1-(E.φ u I.b w).1)
    let A := fun u=>∫ w,F u w ∂μ
    (∫ w,lightKernelImpulse K E I back z w ∂μ)=impulseVec I.h (I.from' back) (I.to' back) A ∧
      IntervalIntegrable A volume (I.from' back) (I.to' back) ∧
      IntervalIntegrable (fun u=>((I.to' back-u)/I.h) • A u) volume (I.from' back) (I.to' back) := by
  intro μ F A
  let s := I.from' back
  let t := I.to' back
  have hIcc : uIcc s t=Icc I.a I.b := by cases back <;> simp [s,t,Step.from',Step.to',uIcc_of_le ht.order,uIcc_comm I.b I.a]
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have ha : I.a∈paddedWindow E.T pad := ⟨by linarith [ht.start,hE.data.pad_pos],by linarith [ht.order,ht.stop,hE.data.pad_pos]⟩
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData I.b hb).1
  let ν := volume.restrict (uIoc s t)
  haveI : IsFiniteMeasure ν := ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact measure_uIoc_lt_top⟩
  let cl := fun u=>max I.a (min u I.b)
  have hcl : Continuous cl := continuous_const.max (continuous_id.min continuous_const)
  have hclW (u : ℝ) : cl u∈paddedWindow E.T pad :=
    (ordConnected_Ioo).out ha hb ⟨le_max_left _ _,max_le ht.order (min_le_right _ _)⟩
  have hclEq (u : ℝ) (hu : u∈uIcc s t) : cl u=u := by
    rw [hIcc] at hu
    unfold cl
    rw [min_eq_left hu.2,max_eq_right hu.1]
  let Fc := fun u w=>F (cl u) w
  have hFc : Continuous (fun p : ℝ×Phase=>Fc p.1 p.2) := by
    have hJ : Continuous (fun p : ℝ×Phase=>E.φ (cl p.1) I.b p.2) :=
      hE.flow.joint_continuous.comp_continuous
        ((hcl.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
        (fun p=>⟨hclW _,hb,mem_univ _⟩)
    have hJ' : Continuous (fun p : ℝ×Phase=>E.φ (cl p.1) I.b z) :=
      hE.flow.joint_continuous.comp_continuous
        ((hcl.comp continuous_fst).prodMk (continuous_const.prodMk continuous_const))
        (fun p=>⟨hclW _,hb,mem_univ _⟩)
    exact (hK.comp (hJ'.fst.sub hJ.fst)).const_smul (charge N)
  have hq : 0≤charge N := by unfold charge; positivity
  have hFb (u : ℝ) (w : Phase) : ‖F u w‖≤charge N*B := by unfold F; rw [norm_smul,Real.norm_of_nonneg hq]; exact mul_le_mul_of_nonneg_left (hcap _) hq
  have hFcbd (u : ℝ) (w : Phase) : ‖Fc u w‖≤charge N*B := hFb _ _
  let W := fun u=>(t-cl u)/I.h
  have hW : Continuous W := (continuous_const.sub hcl).div_const _
  have hWbd (u : ℝ) : |W u|≤1 := by
    have hclmem : cl u∈Icc I.a I.b := ⟨le_max_left _ _,max_le ht.order (min_le_right _ _)⟩
    unfold W
    rw [abs_div,abs_of_pos hh,div_le_one hh]
    apply abs_le.mpr
    cases back <;> simp [t,Step.to'] <;> constructor <;> linarith [hclmem.1,hclmem.2,ht.length]
  let Fw := fun u w=>W u • Fc u w
  have hFw : Continuous (fun p : ℝ×Phase=>Fw p.1 p.2) := (hW.comp continuous_fst).smul hFc
  have hFwbd (u : ℝ) (w : Phase) : ‖Fw u w‖≤charge N*B := by
    unfold Fw
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hWbd u)).trans (hFcbd u w)
  have hswap := ib_swap (μ:=μ) (c:=s) (e:=t) hFc.measurable.aemeasurable hFcbd
  have hswapw := ib_swap (μ:=μ) (c:=s) (e:=t) hFw.measurable.aemeasurable hFwbd
  have he (w : Phase) : (∫ u in s..t,F u w)=∫ u in s..t,Fc u w :=
    intervalIntegral.integral_congr fun u hu=>by unfold Fc; rw [hclEq u hu]
  have hew (w : Phase) : (∫ u in s..t,((t-u)/I.h) • F u w)=∫ u in s..t,Fw u w :=
    intervalIntegral.integral_congr fun u hu=>by unfold Fw W Fc; rw [hclEq u hu]
  have hea : (∫ u in s..t,∫ w,Fc u w ∂μ)=∫ u in s..t,A u :=
    intervalIntegral.integral_congr fun u hu=>by unfold Fc A; rw [hclEq u hu]
  have heaw : (∫ u in s..t,∫ w,Fw u w ∂μ)=∫ u in s..t,((t-u)/I.h) • A u := by
    apply intervalIntegral.integral_congr
    intro u hu
    unfold Fw W Fc A
    change (∫ w,((t-cl u)/I.h) • F (cl u) w ∂μ)=((t-u)/I.h) • ∫ w,F u w ∂μ
    rw [integral_smul,hclEq u hu]
  have hUi : Integrable (lightKernelImpulse K E I back z) μ :=
    (integrable_const (charge N*I.h*B)).mono'
      ((light_kernel_impulse_meas hE I ht K hK back).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun w=>by
        -- cap only uses the actual step.
        unfold lightKernelImpulse
        exact light_impulse_bound I.a I.b I.h (charge N*B) ht.order hh ht.length (by positivity) back
          (fun u=>F u w) (fun u _=>hFb u w) |>.trans_eq (by ring))
  refine ⟨?_,?_,?_⟩
  · apply Prod.ext
    · change (ContinuousLinearMap.fst ℝ Pos Pos) (∫ w,lightKernelImpulse K E I back z w ∂μ)=_
      rw [←(ContinuousLinearMap.fst ℝ Pos Pos).integral_comp_comm hUi]
      change (∫ w,(∫ u in s..t,((t-u)/I.h) • F u w) ∂μ)=∫ u in s..t,((t-u)/I.h) • A u
      simp_rw [hew]
      exact hswapw.trans heaw
    · change (ContinuousLinearMap.snd ℝ Pos Pos) (∫ w,lightKernelImpulse K E I back z w ∂μ)=_
      rw [←(ContinuousLinearMap.snd ℝ Pos Pos).integral_comp_comm hUi]
      change (∫ w,(∫ u in s..t,F u w) ∂μ)=∫ u in s..t,A u
      simp_rw [he]
      exact hswap.trans hea
  · have hAi : AEStronglyMeasurable (fun u=>∫ w,Fc u w ∂μ) ν :=
      hFc.measurable.aestronglyMeasurable.integral_prod_right'
    rw [intervalIntegrable_iff]
    apply Integrable.congr (Integrable.mono' (integrable_const (charge N*B)) hAi
      (ae_of_all _ fun u=>by simpa [Measure.real] using norm_integral_le_of_norm_le_const (ae_of_all μ (hFcbd u))))
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    unfold Fc A
    rw [hclEq u (uIoc_subset_uIcc hu)]
  · have hAi : AEStronglyMeasurable (fun u=>∫ w,Fw u w ∂μ) ν :=
      hFw.measurable.aestronglyMeasurable.integral_prod_right'
    rw [intervalIntegrable_iff]
    apply Integrable.congr (Integrable.mono' (integrable_const (charge N*B)) hAi
      (ae_of_all _ fun u=>by simpa [Measure.real] using norm_integral_le_of_norm_le_const (ae_of_all μ (hFwbd u))))
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    unfold Fw W Fc A
    change (∫ w,((t-cl u)/I.h) • F (cl u) w ∂μ)=((t-u)/I.h) • ∫ w,F u w ∂μ
    rw [integral_smul,hclEq u (uIoc_subset_uIcc hu)]

/-- Subtraction of two integrable time responses in impulse space. -/
theorem light_impulse_sub (h a b : ℝ) (F G : ℝ→Pos)
    (hF : IntervalIntegrable F volume a b) (hG : IntervalIntegrable G volume a b)
    (hFw : IntervalIntegrable (fun u=>((b-u)/h) • F u) volume a b)
    (hGw : IntervalIntegrable (fun u=>((b-u)/h) • G u) volume a b) :
    impulseVec h a b (fun u=>F u-G u)=impulseVec h a b F-impulseVec h a b G := by
  unfold impulseVec
  simp only [smul_sub]
  rw [intervalIntegral.integral_sub hFw hGw,intervalIntegral.integral_sub hF hG]
  rfl

/-- The centred sum of raw pair impulses equals the impulse of the
centred instantaneous field of exactly the same source list. -/
theorem light_kernel_centered_sum {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (I : Step N) (ht : I.InTime E.T) (hh : 0<I.h)
    (K : Pos→Pos) (hK : Continuous K) (B : ℝ) (hB : 0≤B) (hcap : ∀ x,‖K x‖≤B)
    (back : Bool) (z : Phase) (w : Config N) (J : Finset (Fin N)) :
    let μ := RepulsiveChaos.markLaw E.f I.b
    let F := fun u w=>charge N • K ((E.φ u I.b z).1-(E.φ u I.b w).1)
    let A := fun u=>∫ w,F u w ∂μ
    let U := lightKernelImpulse K E I back z
    (∑ j∈J,(U (w j)-∫ z',U z' ∂μ))=
      impulseVec I.h (I.from' back) (I.to' back) (fun u=>∑ j∈J,(F u (w j)-A u)) := by
  intro μ F A U
  let s := I.from' back
  let t := I.to' back
  have hIcc : uIcc s t=Icc I.a I.b := by cases back <;> simp [s,t,Step.from',Step.to',uIcc_of_le ht.order,uIcc_comm I.b I.a]
  have hb : I.b∈paddedWindow E.T pad := ⟨by linarith [ht.start,ht.order,hE.data.pad_pos],by linarith [ht.stop,hE.data.pad_pos]⟩
  have ha : I.a∈paddedWindow E.T pad := ⟨by linarith [ht.start,hE.data.pad_pos],by linarith [ht.order,ht.stop,hE.data.pad_pos]⟩
  have hW : Icc I.a I.b⊆paddedWindow E.T pad := fun _ hu=>(ordConnected_Ioo).out ha hb hu
  have hX (w : Phase) : ContinuousOn (fun u=>(E.φ u I.b w).1) (Icc I.a I.b) :=
    (fun u hu=>((hE.flow.deriv I.b hb u (hW hu) w).continuousAt.fst).continuousWithinAt)
  have hF (w : Phase) : ContinuousOn (fun u=>F u w) (uIcc s t) := by
    rw [hIcc]
    exact ((hK.comp_continuousOn ((hX z).sub (hX w))).const_smul (charge N))
  have hFw (w : Phase) : ContinuousOn (fun u=>((t-u)/I.h) • F u w) (uIcc s t) :=
    (show Continuous (fun u:ℝ=>(t-u)/I.h) by fun_prop).continuousOn.smul (hF w)
  obtain ⟨hmean,hAi,hAiw⟩ := light_kernel_impulse_mean hE I ht hh K hK B hB hcap back z
  rw [light_impulse_sum J I.h s t (fun j u=>F u (w j)-A u)
    (fun j _=>(hF (w j)).intervalIntegrable.sub hAi)
    (fun j _=>by simp_rw [smul_sub]; exact (hFw (w j)).intervalIntegrable.sub hAiw)]
  apply sum_congr rfl
  intro j _
  rw [light_impulse_sub I.h s t (fun u=>F u (w j)) A (hF (w j)).intervalIntegrable hAi
    (hFw (w j)).intervalIntegrable hAiw,←hmean]
  rfl

end ChaosF.Proofs
