module
public import ChaosF.Section5.Proofs.FutureMatrixDyadicMoments

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter ChaosF.S3
open scoped ENNReal

noncomputable def futureMatrixIntegrand (E : Env) (t₀ h d : ℝ) (x y : Phase) (t : ℝ) : ℝ :=
    ((max d ‖(ref E.φ t₀ (-RepulsiveChaos.tpClamp h t) x).1-(ref E.φ t₀ (-RepulsiveChaos.tpClamp h t) y).1‖)^3)⁻¹

noncomputable def futureMatrixKernel (E : Env) (t₀ h d q : ℝ) (x y : Phase) : ℝ :=
    q/h*∫ t in Ioc 0 h,futureMatrixIntegrand E t₀ h d x y t

theorem future_matrix_integrand_meas {E : Env} {pad Cf cf t₀ h : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad) (hh : 0≤h)
    (hW : ∀ t∈Icc 0 h,t₀-t∈paddedWindow E.T pad) (d : ℝ) :
    Measurable (fun p : (Phase×Phase)×ℝ=>futureMatrixIntegrand E t₀ h d p.1.1 p.1.2 p.2) := by
  let t := fun p : (Phase×Phase)×ℝ=> -RepulsiveChaos.tpClamp h p.2
  have ht : Continuous t := ((RepulsiveChaos.tpClamp_continuous h).comp continuous_snd).neg
  have htw (p : (Phase×Phase)×ℝ) : t₀+t p∈paddedWindow E.T pad := by simp only [t,← sub_eq_add_neg]; exact hW _ (RepulsiveChaos.tpClamp_mem hh p.2)
  have hcont (f : (Phase×Phase)×ℝ→Phase) (hf : Continuous f) : Continuous (fun p=>ref E.φ t₀ (t p) (f p)) :=
    hE.flow.joint_continuous.comp_continuous ((continuous_const.add ht).prodMk (continuous_const.prodMk hf))
      (fun p=>⟨htw p,ht₀,mem_univ _⟩)
  have h₁ := (hcont (fun p=>p.1.1) continuous_fst.fst).measurable
  have h₂ := (hcont (fun p=>p.1.2) continuous_fst.snd).measurable
  exact ((measurable_const.max (h₁.fst.sub h₂.fst).norm).pow_const 3).inv

theorem future_matrix_integrand_bounds (E : Env) (t₀ h d : ℝ) (hd : 0<d) (x y : Phase) (t : ℝ) :
    0≤futureMatrixIntegrand E t₀ h d x y t ∧ futureMatrixIntegrand E t₀ h d x y t≤(d^3)⁻¹ := by
  unfold futureMatrixIntegrand
  exact ⟨by positivity,inv_anti₀ (by positivity) (by gcongr; exact le_max_left _ _)⟩

theorem future_matrix_kernel_facts {E : Env} {pad Cf cf t₀ h d q : ℝ}
    (hE : E.Good pad Cf cf) (ht₀ : t₀∈paddedWindow E.T pad) (hh : 0<h)
    (hW : ∀ t∈Icc 0 h,t₀-t∈paddedWindow E.T pad) (hd : 0<d) (hq : 0≤q) :
    Measurable (Function.uncurry (futureMatrixKernel E t₀ h d q)) ∧
      (∀ x y,futureMatrixKernel E t₀ h d q x y=futureMatrixKernel E t₀ h d q y x) ∧
      ∀ x y,0≤futureMatrixKernel E t₀ h d q x y ∧ futureMatrixKernel E t₀ h d q x y≤q/d^3 := by
  have hgm := future_matrix_integrand_meas hE ht₀ hh.le hW d
  have hg := hgm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (0:ℝ) h))
  refine ⟨measurable_const.mul hg.measurable,?_,?_⟩
  · intro x y
    unfold futureMatrixKernel
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    dsimp only [futureMatrixIntegrand]
    rw [norm_sub_rev]
  · intro x y
    have hbound := future_matrix_integrand_bounds E t₀ h d hd x y
    have h := integral_mono_of_nonneg (μ:=volume.restrict (Ioc (0:ℝ) h))
      (Eventually.of_forall fun t=>(hbound t).1) (by
        letI : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) h)) := Real.isFiniteMeasure_restrict_Ioc _ _
        exact integrable_const ((d^3)⁻¹)) (Eventually.of_forall fun t=>(hbound t).2)
    rw [setIntegral_const,smul_eq_mul,Measure.real_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hh.le] at h
    unfold futureMatrixKernel
    refine ⟨mul_nonneg (div_nonneg hq hh.le) (integral_nonneg fun t=>(hbound t).1),?_⟩
    exact (mul_le_mul_of_nonneg_left h (div_nonneg hq hh.le)).trans_eq (by field_simp)

end ChaosF.Proofs
