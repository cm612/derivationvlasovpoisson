module

public import RieszChaos.ProofsB.Dense.DiagonalPhysicalScore
public import RieszChaos.ProofsB.Dense.SingleGroupCompression
public import RieszChaos.ProofsB.InfoGram.ShortRegPulledJointMeasurable

/-! # One actual retained regularized group has a small diagonal budget -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory
open scoped ENNReal

theorem dense_short_regularised_group_physical {T τ : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hf : SoftProfileCoulomb T f) (hT : 0 < T)
    (H : SoftVlasovFrameFields T f Φ)
    (hComp : ∀ t s r z,Φ t s (Φ s r z)=Φ t r z)
    (hConv : ∀ s∈Icc 0 τ,∀ t∈Icc 0 τ,∀ (y v w : Pos) (d : ℝ),0 < d →
      (∫⁻ z : Pos,ENNReal.ofReal (((d+‖z‖)^2 *
        (d+‖(Φ t s (y+z,v)).1-(Φ t s (y,w)).1‖)^2)⁻¹)) ≤
        ENNReal.ofReal (648*Real.pi/(d+|t-s| *‖v-w‖)))
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {m : ℕ} (hm : 2 ≤ m)
    {ξ t R R₀ F B E S D : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (htT : t ≤ T)
    (htτ : 2*t ≤ τ) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hS : 0 ≤ S) (hD : 0 ≤ D) (v₀ : Pos)
    (hΦm : Measurable (fun z : (ℝ×ℝ)×Phase=>Φ z.1.1 z.1.2 z.2))
    (V : Finset Phase) (hV : V⊆tbCentres R₀ m)
    (hDen : ∀ a∈V,0 ≤ tbDen (vlasovMeasure f 0) m a ∧ tbDen (vlasovMeasure f 0) m a ≤ D)
    (hU : MeasurableSet (denseRetainedCellEnvelope V m))
    (hcell : ∀ p∈denseRetainedCellEnvelope V m,∀ s∈Ioc 0 t,let q := densePairFlow Φ s 0 p
      q.1.1∈closedBall (0:Pos) R ∧ q.1.2∈closedBall v₀ (2*ξ) ∧
        q.2.2-q.1.2∈ball (0:Pos) (4*ξ))
    (hbound : ∀ s∈Ioc 0 t,∀ z : Phase,f s z ≤ F)
    (hψ : ∀ s∈Ioc 0 t,∀ z : Phase,‖velocityScore f s z‖ ≤ B)
    (hscore : ∀ s∈Ioc 0 t,∀ z z' : Phase,
      ‖velocityScore f s z-velocityScore f s z'‖ ≤ S*phaseDist z z')
    (hField : ∀ s∈Ioc 0 t,∀ x : Pos,
      ‖regularisedRieszField 2 χ (((m:ℝ)^4)⁻¹) f s x‖ ≤ E) :
    let μ := vlasovMeasure f 0
    let J (p : Phase×Phase) := J_kernel (regularisedPulledBackKernel 2 χ (((m:ℝ)^4)⁻¹) f Φ) t p.1 p.2
    let C := 2*B*E+2*B*(ξ^2)⁻¹
    let c := (8*648*224)*Real.pi^2*tbW^2*R^3
    ∑ q∈V ×ˢ V,(∫ p : Phase×Phase,bumpAt m q.1 p.1*bumpAt m q.2 p.2*J p ∂(μ.prod μ))^2  ≤ 
      D^2*(64*(5*S)^2*F^2*c*t*ξ^7*Real.log m+2*C^2*t^2) := by
  intro μ J C c
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < m := by omega
  let d := ((m:ℝ)^4)⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have hs {s : ℝ} (hs : s∈Ioc (0:ℝ) t) : s∈softTimeInterval T := ⟨hs.1.le,hs.2.trans htT⟩
  letI : IsProbabilityMeasure μ := soft_isProbabilityMeasure_zero hf hT
  have hsProb (s : ℝ) (hst : s∈Ioc (0:ℝ) t) : IsProbabilityMeasure (vlasovMeasure f s) :=
    ecm1_isProbabilityMeasure_vlasovMeasure H inferInstance (hs hst)
  have hI (p : Phase×Phase) : IntervalIntegrable
      (fun s=>bKernel (regularisedPulledBackKernel 2 χ d f Φ) s p.1 p.2) volume 0 t := by
    have hC (a b : Phase) := (ecm1_regPulled_continuousOn_time hf H hT hχ hd a b).mono
      (show Icc (0:ℝ) t⊆softTimeInterval T from Icc_subset_Icc_right htT)
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (hC p.1 p.2).add (hC p.2 p.1)
  have hK := infoGram_short_reg_pulled_joint_measurable hf H hT hχ hd htT
  have hM : Measurable (fun p : ℝ×(Phase×Phase)=>(Ioc (0:ℝ) t).indicator
      (fun s=>bKernel (regularisedPulledBackKernel 2 χ d f Φ) s p.2.1 p.2.2) p.1) := by
    have Hm := hK.add (hK.comp (measurable_fst.prodMk (measurable_swap.comp measurable_snd)))
    convert Hm using 1
    funext p
    by_cases hp : p.1∈Ioc (0:ℝ) t
    · simp [Function.comp_def,bKernel,symmetrisedKernel,transposedKernel,hp]
    · simp [Function.comp_def,hp]
  have hJ : Measurable J := by
    have hJ' := (hM.stronglyMeasurable.integral_prod_left' (μ:=volume)).measurable
    convert hJ' using 1
    funext p
    dsimp [J,J_kernel,d]
    rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le ht]
  have hz := dense_actual_regularised_diagonal_physical_measure
    (fun t _ s _ z=>hComp t s 0 z) hConv hχ hm' hξ hξ1 ht ht1 htτ hR
    hF hB hE hS v₀ (fun s hst=>H.pushes_measure s (hs hst))
    (fun s hst=>letI := hsProb s hst; inferInstance)
    (fun s hst=>(hf.regularity.slice_contDiff s (hs hst)).continuous.measurable)
    hΦm _ hU hcell hbound hψ hscore
    (fun p _=>(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hI p)) hField
  have hlog : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by linarith)
  have hA : 0 ≤ 64*(5*S)^2*F^2*c*t*ξ^7*Real.log m := by dsimp [c]; positivity
  have hB' : 0 ≤ 2*C^2*t^2 := by positivity
  have hU' : (μ.prod μ) (denseRetainedCellEnvelope V m) ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  have hbound' : (∫⁻ p in denseRetainedCellEnvelope V m,ENNReal.ofReal (J p^2) ∂(μ.prod μ)) ≤ 
      ENNReal.ofReal (64*(5*S)^2*F^2*c*t*ξ^7*Real.log m+2*C^2*t^2) := by
    rw [ENNReal.ofReal_add hA hB']
    refine hz.trans ?_
    apply add_le_add_right
    calc
      _ ≤ ENNReal.ofReal (2*C^2*t^2)*1 := by gcongr
      _ = _ := mul_one _
  exact dense_single_group_compression μ hm₀ R₀ V hV J hJ hD (add_nonneg hA hB') hDen hbound'

end RieszChaos.ProofsB
