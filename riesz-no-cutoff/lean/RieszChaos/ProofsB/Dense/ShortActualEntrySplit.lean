module

public import RieszChaos.ProofsB.Dense.ShortSymKernelL1
public import RieszChaos.ProofsB.ECM1UniformOpNorm
public import RieszChaos.ProofsB.Dense.ShortIntegratedEntryDifference
public import RieszChaos.ProofsB.InfoGram.ShortPulledJointMeasurable
public import RieszChaos.ProofsB.InfoGram.ShortEncounterCount

/-! # The actual uncut grid entry splits into the truncated entry and the core -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 1200000 in
theorem dense_short_actual_entry_split {T : ℝ} {f : ℝ→Phase→ℝ}
    (hf : SoftProfileCoulomb T f) {Φ : ℝ→ℝ→Phase→Phase} (H : IsSoftVlasovFrameOn T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {t F B R D : ℝ} {m : ℕ}
    (ht : t∈softTimeInterval T) (hT : 0 < T) (hm : 0 < m) (hF : 0 ≤ F) (hB : 0 ≤ B)
    (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hρ : ∀ s∈softTimeInterval T,∀ x, |spatialDensity f s x| ≤ F)
    (hψ : ∀ s∈softTimeInterval T,∀ p, ‖velocityScore f s p‖ ≤ B)
    {Cr : ℝ≥0∞} (hCr : Cr < ⊤)
    (hrow : ∀ s∈softTimeInterval T,∀ z,
      ∫⁻ q,‖pulledBackKernel 2 f Φ s z q‖ₑ ∂(vlasovMeasure f 0) ≤ Cr)
    (hpos : ∀ a∈tbCentres R m,0 < tbDen (vlasovMeasure f 0) m a)
    (hDb : ∀ a∈tbCentres R m,tbDen (vlasovMeasure f 0) m a ≤ D) :
    let μ := vlasovMeasure f 0
    let d := ((m:ℝ)^4)⁻¹
    let K (a b : Phase) := ∫ p : Phase×Phase,bumpAt m a p.1*bumpAt m b p.2*
      J_kernel (regularisedPulledBackKernel 2 χ d f Φ) t p.1 p.2 ∂(μ.prod μ)
    let C := 4*B*F*(∫ z in ball (0:Pos) 2, ‖rieszKernel 2 z‖)*t
    ∃ Q : Phase→Phase→ℝ,
      (∀ a b,infoGramShortTbEntry f Φ m t a b=K a b+Q a b) ∧
      matrixHSSq (fun i j=>Q (tbCen R m i) (tbCen R m j)) ≤ D^2*((2*R+5)^6*C^2*((m:ℝ)^2)⁻¹) := by
  intro μ d K C
  letI : IsProbabilityMeasure μ := soft_isProbabilityMeasure_zero hf hT
  have hd : 0 < d := by dsimp only [d]; positivity
  let Hf : SoftVlasovFrameFields T f Φ := ⟨H.identity,H.composition,H.contDiffOn,
    H.contDiffOn_backward,H.deriv,H.pushes_measure,H.pushes_measure_backward⟩
  let P := pulledBackKernel 2 f Φ
  let G := regularisedPulledBackKernel 2 χ d f Φ
  let diff (s : ℝ) (z q : Phase) := bKernel P s z q-bKernel G s z q
  let Q (a b : Phase) := ∫ p : Phase×Phase,bumpAt m a p.1*bumpAt m b p.2*
    (∫ s in (0:ℝ)..t,diff s p.1 p.2) ∂(μ.prod μ)
  have hp := infoGram_short_pulled_joint_measurable hf Hf hT ht.2
  have hg := infoGram_short_reg_pulled_joint_measurable hf Hf hT hχ hd ht.2
  have hPm (s : ℝ) (hs : s∈softTimeInterval T) : Measurable (Function.uncurry (P s)) := by
    have hΦ : Measurable (Φ s 0) := (H.pushes_measure s hs).measurable
    exact RieszChaos.Proofs.pr_uncurry_comp_measurable (K:=linearisedKernel 2 f s)
      (ecm1_linK_measurable hf hT hs) hΦ
  have hP := dense_short_sym_kernel_L1 (T:=T) (t:=t) (f:=f) ht P hCr hrow hp hPm
  obtain ⟨C',hC',hgRow,_⟩ := ecm1_reg_pulled_bounds_uniform hf Hf hT hχ
  have hG := dense_short_sym_kernel_L1 (T:=T) (t:=t) (f:=f) ht G hC' (hgRow d) hg
    (fun s hs=>ecm1_reg_pulled_measurable hf Hf hT hχ hd hs)
  have hsplit (a b : Phase) :=
    dense_short_integrated_entry_difference μ ht.1 m a b (bKernel P) (bKernel G) hP hG
  refine ⟨Q,fun a b=>(hsplit a b).2,?_⟩
  have hKmeas {L : ℝ→Phase→Phase→ℝ}
      (hL : Measurable (fun p : ℝ×(Phase×Phase)=>
        (Ioc (0:ℝ) t).indicator (fun s=>L s p.2.1 p.2.2) p.1)) :
      Measurable (fun p : ℝ×(Phase×Phase)=>
        (Ioc (0:ℝ) t).indicator (fun s=>bKernel L s p.2.1 p.2.2) p.1) := by
    have HL := hL.add (hL.comp (measurable_fst.prodMk (measurable_swap.comp measurable_snd)))
    convert HL using 1
    funext p
    by_cases hp : p.1∈Ioc (0:ℝ) t <;>
      simp [Function.comp_def,bKernel,symmetrisedKernel,transposedKernel,hp]
  have hDiff : Measurable (fun p : ℝ×(Phase×Phase)=>
        (Ioc (0:ℝ) t).indicator (fun s=>diff s p.2.1 p.2.2) p.1) := by
    have HL := (hKmeas hp).sub (hKmeas hg)
    convert HL using 1
    funext p
    by_cases hp : p.1∈Ioc (0:ℝ) t <;> simp [diff,hp,P,G]
  exact dense_actual_grid_cutoff_budget hf H hχ ht.1 hT ht.2 hm hF hB hR hD
    hρ hψ hpos hDb hDiff (fun a _ b _=>(hsplit a b).1)

end RieszChaos.ProofsB
