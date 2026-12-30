module

public import RieszChaos.ProofsB.ZeroSub.ZstJoint
public import RieszChaos.ProofsB.VarSup.CylinderTilt
public import RieszChaos.ProofsB.VarSup.CylinderDense

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

section

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
  {hf : FlatProfile α T f} {HF : ZsbFamily α T f F (rieszField α f)}

/-- The Gaussian log likelihood is measurable almost everywhere and defines
a probability tilt. -/
theorem zst_cylinder_tilt (P : ZstExperiment hf HF) (t : processTimeInterval T) :
    letI := P.W.mΩ
    AEMeasurable (P.logL t) P.W.μ ∧
      Integrable (fun z => Real.exp (-P.logL t z)) P.W.μ ∧
      (∫ z, Real.exp (-P.logL t z) ∂P.W.μ) = 1 ∧
      IsProbabilityMeasure (P.tilt t) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let res := P.res t (mem_profileTimeInterval_of_mem_processTimeInterval t.2)
  have hChaos : AEMeasurable (secondChaos res P.W.W P.W.μ) P.W.μ :=
    (isSecondChaosLimit_secondChaos_of_isonormal res P.W.isonormal).1.aemeasurable
  have hlog : AEMeasurable (P.logL t) P.W.μ := by
    unfold ZstExperiment.logL
    exact (aemeasurable_const.mul hChaos).add aemeasurable_const
  have hnorm :
      Integrable (fun z => Real.exp (-P.logL t z)) P.W.μ ∧
        (∫ z, Real.exp (-P.logL t z) ∂P.W.μ) = 1 :=
    varSup_laplace_normalized P.W.isonormal res
  refine ⟨hlog, hnorm.1, hnorm.2, ⟨?_⟩⟩
  rw [ZstExperiment.tilt, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hnorm.1
      (Eventually.of_forall fun _ => (Real.exp_pos _).le), hnorm.2, ENNReal.ofReal_one]

/-- A bounded continuous test under the Gaussian tilt equals its
likelihood-weighted integral under the original law. -/
theorem zst_cylinder_integral (P : ZstExperiment hf HF) (t : processTimeInterval T)
    {E : Type*} [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E]
    (X : P.W.Ω → E) (hX : letI := P.W.mΩ; Measurable X)
    (H : BoundedContinuousFunction E ℝ) :
    letI := P.W.mΩ
    Integrable (fun z => Real.exp (-P.logL t z) * H (X z)) P.W.μ ∧
      (∫ z, Real.exp (-P.logL t z) * H (X z) ∂P.W.μ) = ∫ z, H (X z) ∂P.tilt t := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  obtain ⟨hlog, _, _, hprob⟩ := zst_cylinder_tilt P t
  let _ : IsProbabilityMeasure (P.tilt t) := hprob
  let W (z : P.W.Ω) := ENNReal.ofReal (Real.exp (-P.logL t z))
  let g (z : P.W.Ω) := H (X z)
  have hW : AEMeasurable W P.W.μ :=
    (Real.continuous_exp.measurable.comp_aemeasurable hlog.neg).ennreal_ofReal
  have hWfin (z : P.W.Ω) : W z < (⊤ : ℝ≥0∞) := ENNReal.ofReal_lt_top
  have hg : Measurable g := H.continuous.measurable.comp hX
  have hi : Integrable g (P.tilt t) :=
    (integrable_const ‖H‖).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun z => H.norm_coe_le_norm (X z))
  have he (z : P.W.Ω) : (W z).toReal • g z = Real.exp (-P.logL t z) * H (X z) := by
    rw [show W z = ENNReal.ofReal (Real.exp (-P.logL t z)) from rfl,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
  have hi' : Integrable (fun z => (W z).toReal • g z) P.W.μ :=
    (integrable_withDensity_iff_integrable_smul₀' hW (Eventually.of_forall hWfin)).mp hi
  have he' : (∫ z, g z ∂P.tilt t) = ∫ z, (W z).toReal • g z ∂P.W.μ :=
    integral_withDensity_eq_integral_toReal_smul₀ hW (Eventually.of_forall hWfin) g
  exact ⟨by simpa only [he] using hi', by simpa only [he] using he'.symm⟩

end

section

/-- Smooth centered functions with bounded values and first derivatives
approximate every centered real (L^2) class for the initial law. -/
theorem zst_cylinder_dense {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (x : Lp ℝ 2 (vlasovMeasure f 0))
    (hx : (∫ z, x z ∂vlasovMeasure f 0) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Phase → ℝ, ContDiff ℝ 1 g ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ z, |g z| ≤ C ∧ ‖fderiv ℝ g z‖ ≤ C) ∧
      (∫ z, g z ∂vlasovMeasure f 0) = 0 ∧
      ∃ hg : MemLp g 2 (vlasovMeasure f 0), ‖hg.toLp g - x‖ < ε := by
  let μ := vlasovMeasure f 0
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure_zero
  have hε₃ : 0 < ε / 3 := by positivity
  obtain ⟨v, hv₀, hvs, hvnear⟩ := (Lp.memLp x).exist_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num) hε₃
  have hvi : MemLp v 2 μ := hvs.continuous.memLp_of_hasCompactSupport hv₀
  let y := hvi.toLp v
  have hnear : ‖y - x‖ ≤ ε / 3 := by
    have heq : eLpNorm (⇑(x - y)) 2 μ = eLpNorm (⇑x - v) 2 μ := by
      apply eLpNorm_congr_ae
      exact (Lp.coeFn_sub x y).trans (EventuallyEq.rfl.sub hvi.coeFn_toLp)
    rw [norm_sub_rev, Lp.norm_def, heq, ← ENNReal.toReal_ofReal hε₃.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvnear
  let a := ∫ z, v z ∂μ
  let g (z : Phase) := v z - a
  have ha : integralCLM₂ μ (y - x) = a := by
    rw [map_sub, integralCLM₂_apply, integralCLM₂_apply, hx, sub_zero]
    exact integral_congr_ae hvi.coeFn_toLp
  have hconst (c : ℝ) : ‖Lp.const 2 μ c‖ = ‖c‖ := by
    rw [Lp.norm_const' (μ := μ) (p := 2) (c := c) (by norm_num) (by norm_num), probReal_univ, Real.one_rpow, mul_one]
  have haBound : ‖a‖ ≤ ‖y - x‖ := by
    rw [← ha, integralCLM₂, innerSL_apply_apply]
    calc
      _ ≤ ‖Lp.const 2 μ (1 : ℝ)‖ * ‖y - x‖ := norm_inner_le_norm (𝕜 := ℝ) _ _
      _ = _ := by rw [hconst, norm_one, one_mul]
  have hv₁ : ContDiff ℝ 1 v := hvs.of_le (by simp)
  have hcont : ContDiff ℝ 1 g := hv₁.sub contDiff_const
  have hg : MemLp g 2 μ := hvi.sub (memLp_const a)
  refine ⟨g, hcont, ?_, ?_, hg, ?_⟩
  · obtain ⟨Cv, hCv⟩ := hv₀.exists_bound_of_continuous hvs.continuous
    obtain ⟨Cd, hCd⟩ := (hv₀.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
      (hv₁.continuous_fderiv (by simp))
    let C := max (Cv + ‖a‖) Cd
    have hC : 0 ≤ C := (norm_nonneg _).trans ((hCd 0).trans (le_max_right _ _))
    refine ⟨C, hC, fun z => ⟨?_, ?_⟩⟩
    · rw [← Real.norm_eq_abs]
      calc
        ‖g z‖ ≤ ‖v z‖ + ‖a‖ := norm_sub_le (v z) a
        _ ≤ Cv + ‖a‖ := add_le_add (hCv z) le_rfl
        _ ≤ C := le_max_left _ _
    · change ‖fderiv ℝ (fun q => v q - a) z‖ ≤ C
      rw [fderiv_sub_const]
      exact (hCd z).trans (le_max_right _ _)
  · change (∫ z, v z - a ∂μ) = 0
    rw [integral_sub (hvi.integrable (by norm_num)) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  · change ‖(hvi.sub (memLp_const a)).toLp (v - fun _ => a) - x‖ < ε
    rw [MemLp.toLp_sub hvi (memLp_const a), MemLp.toLp_const]
    change ‖y - Lp.const 2 μ a - x‖ < ε
    rw [sub_right_comm y]
    have hdist := norm_sub_le (y - x) (Lp.const 2 μ a)
    rw [hconst] at hdist
    linarith

end

#print axioms zst_cylinder_tilt
#print axioms zst_cylinder_integral
#print axioms zst_cylinder_dense

end RieszChaos.ProofsB
