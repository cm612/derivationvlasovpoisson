module

public import RieszChaos.ProofsB.Dense.CutoffPulledSchur
public import RieszChaos.ProofsB.Dense.SchurCompressionBound

/-! # The genuine symmetrised omitted-core operator and its cutoff scale -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 600000 in
/-- The actual time-integrated symmetrised omitted core has operator
norm (O(td)). This includes the change in the self-consistent
centring field, not only the physical interaction. -/
theorem dense_actual_cutoff_operator {T : ℝ} {f : ℝ→Phase→ℝ} (hf : SoftProfileCoulomb T f)
    {Φ : ℝ→ℝ→Phase→Phase} (H : IsSoftVlasovFrameOn T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {t d F B : ℝ}
    (ht : 0≤t) (hT : 0<T) (htT : t≤T)
    (hd : 0<d) (hF : 0≤F) (hB : 0≤B)
    (hρ : ∀ s∈softTimeInterval T,∀ x, |spatialDensity f s x|≤F)
    (hψ : ∀ s∈softTimeInterval T,∀ p, ‖velocityScore f s p‖≤B)
    (hm : Measurable (fun p : ℝ×(Phase×Phase)=>
      (Ioc (0:ℝ) t).indicator (fun s=>bKernel (pulledBackKernel 2 f Φ) s p.2.1 p.2.2-
        bKernel (regularisedPulledBackKernel 2 χ d f Φ) s p.2.1 p.2.2) p.1)) :
    let μ := vlasovMeasure f 0
    let Q (p q : Phase) := ∫ s in (0:ℝ)..t,
      (bKernel (pulledBackKernel 2 f Φ) s p q-
        bKernel (regularisedPulledBackKernel 2 χ d f Φ) s p q)
    ∃ S : Lp ℝ 2 μ→L[ℝ] Lp ℝ 2 μ,
      ‖S‖≤4*B*F*(∫ z in Metric.ball (0:Pos) 2, ‖rieszKernel 2 z‖)*d*t ∧
      ∀ g : Lp ℝ 2 μ,∀ᵐ p ∂μ,(S g : Phase→ℝ) p=∫ q,Q p q*(g : Phase→ℝ) q ∂μ := by
  let μ := vlasovMeasure f 0
  letI : IsProbabilityMeasure μ := soft_isProbabilityMeasure_zero hf hT
  let P (s : ℝ) (p q : Phase) :=
    pulledBackKernel 2 f Φ s p q-regularisedPulledBackKernel 2 χ d f Φ s p q
  let K (s : ℝ) (p q : Phase) :=
    (Ioc (0:ℝ) t).indicator (fun s=>bKernel (pulledBackKernel 2 f Φ) s p q-
        bKernel (regularisedPulledBackKernel 2 χ d f Φ) s p q) s
  let C := 2*B*F*tailBallR d
  have hC : 0≤C := by dsimp [C]; positivity [tailBallR_nonneg d]
  have hP (s : ℝ) (hs : s∈Ioc 0 t) :
      (∀ p,∫⁻ q,ENNReal.ofReal |P s p q| ∂μ ≤ ENNReal.ofReal C) ∧
      (∀ q,∫⁻ p,ENNReal.ofReal |P s p q| ∂μ ≤ ENNReal.ofReal C) := by
    have hs' : s∈softTimeInterval T := ⟨hs.1.le,hs.2.trans htT⟩
    letI := soft_isProbabilityMeasure hf hT H hs'
    exact (dense_cutoff_pulled_schur hf H hχ hs' hd hF hB (hρ s hs') (hψ s hs')).2
  have hpt (s : ℝ) (hs : s∈Ioc 0 t) (p q : Phase) :
      ‖K s p q‖ₑ≤ENNReal.ofReal |P s p q|+ENNReal.ofReal |P s q p| := by
    unfold K
    rw [indicator_of_mem hs,Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    have h : bKernel (pulledBackKernel 2 f Φ) s p q-
        bKernel (regularisedPulledBackKernel 2 χ d f Φ) s p q = P s p q+P s q p := by
      unfold bKernel symmetrisedKernel transposedKernel P
      ring
    rw [h]
    exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
  have hrow (s : ℝ) (hs : s∈Ioc 0 t) (p : Phase) :
      (∫⁻ q,‖K s p q‖ₑ ∂μ)≤ENNReal.ofReal (2*C) := by
    have hs' : s∈softTimeInterval T := ⟨hs.1.le,hs.2.trans htT⟩
    letI := soft_isProbabilityMeasure hf hT H hs'
    have hp := (dense_cutoff_pulled_schur hf H hχ hs' hd hF hB (hρ s hs') (hψ s hs')).1
    have hPm : Measurable (fun q=>P s p q) := by
      change Measurable ((fun z : Phase×Phase=>P s z.1 z.2) ∘ (fun q : Phase=>(p,q)))
      exact hp.comp (measurable_const.prodMk measurable_id)
    have hP' : Measurable (fun q=>ENNReal.ofReal |P s p q|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hPm)
    have H' := lintegral_mono (μ:=μ) (fun q=>hpt s hs p q)
    rw [lintegral_add_left hP'] at H'
    exact H'.trans ((add_le_add ((hP s hs).1 p) ((hP s hs).2 p)).trans_eq (by
      rw [← ENNReal.ofReal_add hC hC,two_mul]))
  have hcol (s : ℝ) (hs : s∈Ioc 0 t) (q : Phase) :
      (∫⁻ p,‖K s p q‖ₑ ∂μ)≤ENNReal.ofReal (2*C) := by
    have H' : (fun p=>K s p q) = K s q := by
      funext p
      unfold K
      rw [indicator_of_mem hs,indicator_of_mem hs]
      simp only [bKernel,symmetrisedKernel,transposedKernel,add_comm]
    exact (lintegral_congr (fun p=>congrArg (fun a : ℝ=>‖a‖ₑ) (congrFun H' p))).le.trans
      (hrow s hs q)
  obtain ⟨S,hS,hrep⟩ := dense_integrated_schur_operator μ K hm ht (by positivity : 0≤2*C) hrow hcol
  refine ⟨S,?_ ,?_⟩
  · dsimp [C] at hS
    rw [tailBallR_eq d hd] at hS
    exact hS.trans_eq (by ring)
  · intro g
    filter_upwards [hrep g] with p hp
    rw [hp]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q=>by
      have Hq : (∫ s in (0:ℝ)..t,K s p q) = ∫ s in (0:ℝ)..t,
          bKernel (pulledBackKernel 2 f Φ) s p q-
          bKernel (regularisedPulledBackKernel 2 χ d f Φ) s p q := by
        rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
        exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono
          (fun s hs=>indicator_of_mem hs _))
      exact congrArg (fun a : ℝ=>a*(g : Phase→ℝ) q) Hq

end RieszChaos.ProofsB
