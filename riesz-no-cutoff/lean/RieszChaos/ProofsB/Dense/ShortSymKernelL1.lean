module

public import RieszChaos.ProofsB.InfoGram.ShortJTimeIntegrable
public import RieszChaos.ProofsB.InfoGram.ShortRegPulledJointMeasurable

/-! # Joint time integrability for symmetrized kernels on the actual strip -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- Time integration only requires the row bound; the transpose is
handled by swapping two factors of the same initial law. -/
theorem dense_short_sym_kernel_L1 {T t : ℝ} {f : ℝ→Phase→ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)] (ht : t∈softTimeInterval T)
    (K : ℝ→Phase→Phase→ℝ) {C : ℝ≥0∞} (hC : C < ⊤)
    (hrow : ∀ s∈softTimeInterval T,∀ p,
      ∫⁻ q,‖K s p q‖ₑ ∂(vlasovMeasure f 0) ≤ C)
    (hmeas : Measurable (fun p : ℝ×(Phase×Phase)=>
      (Ioc (0:ℝ) t).indicator (fun s=>K s p.2.1 p.2.2) p.1))
    (hslice : ∀ s∈softTimeInterval T,Measurable (Function.uncurry (K s))) :
    Integrable (fun p : ℝ×(Phase×Phase)=>bKernel K p.1 p.2.1 p.2.2)
      ((volume.restrict (Ioc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  let μ := vlasovMeasure f 0
  let ν := (volume : Measure ℝ).restrict (uIoc 0 t)
  have hu : uIoc (0:ℝ) t=Ioc 0 t := uIoc_of_le ht.1
  have hsub : uIoc (0:ℝ) t⊆profileTimeInterval (T-1) := by
    intro s hs
    rw [hu] at hs
    simpa only [profileTimeInterval,sub_add_cancel] using
      (show s∈Icc 0 T from ⟨hs.1.le,hs.2.trans ht.2⟩)
  have he : profileTimeInterval (T-1)=softTimeInterval T := by
    simp only [profileTimeInterval,softTimeInterval,sub_add_cancel]
  have hAE : ∀ᵐ p : ℝ×(Phase×Phase) ∂(ν.prod (μ.prod μ)),p.1∈Ioc (0:ℝ) t := by
    have h : ∀ᵐ s ∂ν,s∈Ioc (0:ℝ) t := by
      change ∀ᵐ s ∂volume.restrict (uIoc 0 t),s∈Ioc (0:ℝ) t
      rw [hu]
      exact ae_restrict_mem measurableSet_Ioc
    exact Measure.quasiMeasurePreserving_fst.ae h
  have hKm : AEStronglyMeasurable (fun p : ℝ×(Phase×Phase)=>K p.1 p.2.1 p.2.2) (ν.prod (μ.prod μ)) :=
    hmeas.aestronglyMeasurable.congr (hAE.mono fun _ hp=>indicator_of_mem hp _)
  have htime : ν univ < ⊤ := by dsimp [ν]; rw [Measure.restrict_apply_univ,hu]; exact measure_Ioc_lt_top
  have hI : Integrable (fun p : ℝ×(Phase×Phase)=>K p.1 p.2.1 p.2.2) (ν.prod (μ.prod μ)) :=
    ⟨hKm,(tb_lint_time_row hsub (fun s hs=>hslice s (he ▸ hs))
      (fun s hs=>hrow s (he ▸ hs)) hKm).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC (measure_lt_top μ univ)) htime)⟩
  have hswap : MeasurePreserving (Prod.map id Prod.swap) (ν.prod (μ.prod μ)) (ν.prod (μ.prod μ)) :=
    (MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ:=μ) (ν:=μ))
  have hI' := hswap.integrable_comp_of_integrable hI
  have h := hI.add hI'
  change Integrable (fun p : ℝ×(Phase×Phase)=>bKernel K p.1 p.2.1 p.2.2)
    ((volume.restrict (Ioc 0 t)).prod (μ.prod μ))
  rw [← hu]
  exact h

end RieszChaos.ProofsB
