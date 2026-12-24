module
public import ChaosF.Section5.Proofs.DensityIntegralJets
public import CoulombCutoff.Infra.Potential.Derivative
public import CoulombCutoff.Infra.Potential.CutoffError
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Filter CoulombCutoff
open scoped Topology ContDiff

/-- Exponential weight makes the Coulomb majorant integrable at infinity,
while its origin singularity is locally integrable. -/
lemma field_coulomb_exp_integrable (c : ℝ) (hc : 0<c) :
    Integrable (fun y : Pos=>‖coulombKernel 1 y‖*Real.exp (-(c*‖y‖))) := by
  have h := integrable_kernelConv_integrand 1 (ρ:=fun y=>Real.exp (-(c*‖y‖))) (R:=1)
    (integrable_exp_neg_const_mul_norm hc) (fun y=>by
      rw [abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg y])) (0:Pos)
  refine h.norm.congr (Eventually.of_forall fun y=>?_ )
  dsimp only
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,zero_sub,coulombKernel_neg,norm_neg,mul_comm]

/-- Convolution with a measurable operator-valued Coulomb majorant
allows spatially exponential jets to pass under the integral. -/
lemma field_convolution_envelope {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (ρ : ℝ → Pos → Y) (hρ : Continuous (Function.uncurry ρ))
    (C c : ℝ) (hC : 0≤C) (hc : 0<c)
    (hb : ∀ t x,‖ρ t x‖ ≤ C*Real.exp (-(c*‖x‖)))
    (L : Pos → Y →L[ℝ] Z) (hL : AEStronglyMeasurable L volume) (hLb : ∀ y,‖L y‖ ≤ ‖coulombKernel 1 y‖) :
    IntegralEnvelope volume (fun t x y=>L y (ρ t (x-y))) := by
  refine ⟨?_,?_,?_⟩
  · intro t x
    have hm : AEStronglyMeasurable (fun y : Pos => ρ t (x-y)) volume :=
      (hρ.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).aestronglyMeasurable
    have hc : Continuous (fun p : (Y →L[ℝ] Z)×Y=>p.1 p.2) := continuous_fst.clm_apply continuous_snd
    exact hc.comp_aestronglyMeasurable (hL.prodMk hm)
  · exact Eventually.of_forall fun y=>(L y).continuous.comp
      (hρ.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))
  · intro x₀
    let D := C*Real.exp (c*(‖x₀‖+1))
    refine ⟨fun y=>D*(‖coulombKernel 1 y‖*Real.exp (-(c*‖y‖))),(field_coulomb_exp_integrable c hc).const_mul D,?_⟩
    filter_upwards [] with y t x hx
    have hx' : ‖x‖ ≤ ‖x₀‖+1 := by
      have hh := norm_add_le (x-x₀) x₀
      rw [sub_add_cancel] at hh
      linarith
    have hy : ‖y‖ ≤ ‖x-y‖+‖x‖ := by
      have h := norm_sub_le x (x-y)
      rw [show x-(x-y)=y by abel] at h
      linarith
    have he : Real.exp (-(c*‖x-y‖)) ≤ Real.exp (c*(‖x₀‖+1))*Real.exp (-(c*‖y‖)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      ‖L y (ρ t (x-y))‖ ≤ ‖L y‖*‖ρ t (x-y)‖ := (L y).le_opNorm _
      _ ≤ ‖coulombKernel 1 y‖*(C*Real.exp (-(c*‖x-y‖))) :=
        mul_le_mul (hLb y) (hb t _) (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := by dsimp [D]; calc
        _ ≤ ‖coulombKernel 1 y‖*(C*(Real.exp (c*(‖x₀‖+1))*Real.exp (-(c*‖y‖)))) := by gcongr
        _ = _ := by ring

noncomputable local instance fieldCLM1G : NormedAddCommGroup (Pos →L[ℝ] Pos) := inferInstance
noncomputable local instance fieldCLM1S : NormedSpace ℝ (Pos →L[ℝ] Pos) := inferInstance
noncomputable local instance fieldCLM2G : NormedAddCommGroup (Pos →L[ℝ] (Pos →L[ℝ] Pos)) := inferInstance
noncomputable local instance fieldCLM2S : NormedSpace ℝ (Pos →L[ℝ] (Pos →L[ℝ] Pos)) := inferInstance
noncomputable local instance fieldCLM3G : NormedAddCommGroup (Pos →L[ℝ] (Pos →L[ℝ] (Pos →L[ℝ] Pos))) := inferInstance
noncomputable local instance fieldCLM3S : NormedSpace ℝ (Pos →L[ℝ] (Pos →L[ℝ] (Pos →L[ℝ] Pos))) := inferInstance
noncomputable local instance denCLM1G : NormedAddCommGroup (Pos →L[ℝ] ℝ) := inferInstance
noncomputable local instance denCLM1S : NormedSpace ℝ (Pos →L[ℝ] ℝ) := inferInstance
noncomputable local instance denCLM2G : NormedAddCommGroup (Pos →L[ℝ] (Pos →L[ℝ] ℝ)) := inferInstance
noncomputable local instance denCLM2S : NormedSpace ℝ (Pos →L[ℝ] (Pos →L[ℝ] ℝ)) := inferInstance
noncomputable local instance denCLM3G : NormedAddCommGroup (Pos →L[ℝ] (Pos →L[ℝ] (Pos →L[ℝ] ℝ))) := inferInstance
noncomputable local instance denCLM3S : NormedSpace ℝ (Pos →L[ℝ] (Pos →L[ℝ] (Pos →L[ℝ] ℝ))) := inferInstance

noncomputable def fieldPost0 (y : Pos) : ℝ →L[ℝ] Pos :=
  (ContinuousLinearMap.lsmul ℝ ℝ).flip (coulombKernel 1 y)

noncomputable def fieldPost1 (y : Pos) : (Pos →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] Pos) :=
  ContinuousLinearMap.compL ℝ Pos ℝ Pos (fieldPost0 y)

noncomputable def fieldPost2 (y : Pos) : (Pos →L[ℝ] (Pos →L[ℝ] ℝ)) →L[ℝ] (Pos →L[ℝ] (Pos →L[ℝ] Pos)) :=
  ContinuousLinearMap.compL ℝ Pos (Pos →L[ℝ] ℝ) (Pos →L[ℝ] Pos) (fieldPost1 y)

noncomputable def fieldPost3 (y : Pos) : (Pos →L[ℝ] (Pos →L[ℝ] (Pos →L[ℝ] ℝ))) →L[ℝ] (Pos →L[ℝ] (Pos →L[ℝ] (Pos →L[ℝ] Pos))) :=
  ContinuousLinearMap.compL ℝ Pos (Pos →L[ℝ] (Pos →L[ℝ] ℝ)) (Pos →L[ℝ] (Pos →L[ℝ] Pos)) (fieldPost2 y)

lemma fieldPost_meas : Measurable fieldPost0 ∧ Measurable fieldPost1 ∧ Measurable fieldPost2 ∧ Measurable fieldPost3 := by
  have h0 : Measurable fieldPost0 := ((ContinuousLinearMap.lsmul ℝ ℝ).flip).continuous.measurable.comp (measurable_coulombKernel 1)
  have h1 : Measurable fieldPost1 := (ContinuousLinearMap.compL ℝ Pos ℝ Pos).continuous.measurable.comp h0
  have h2 : Measurable fieldPost2 := (ContinuousLinearMap.compL ℝ Pos (Pos →L[ℝ] ℝ) (Pos →L[ℝ] Pos)).continuous.measurable.comp h1
  have h3 : Measurable fieldPost3 := (ContinuousLinearMap.compL ℝ Pos (Pos →L[ℝ] (Pos →L[ℝ] ℝ)) (Pos →L[ℝ] (Pos →L[ℝ] Pos))).continuous.measurable.comp h2
  exact ⟨h0,h1,h2,h3⟩

lemma fieldPost_norm (y : Pos) : ‖fieldPost0 y‖ ≤ ‖coulombKernel 1 y‖ ∧ ‖fieldPost1 y‖ ≤ ‖coulombKernel 1 y‖ ∧
    ‖fieldPost2 y‖ ≤ ‖coulombKernel 1 y‖ ∧ ‖fieldPost3 y‖ ≤ ‖coulombKernel 1 y‖ := by
  have h0 : ‖fieldPost0 y‖ ≤ ‖coulombKernel 1 y‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro a
    change ‖a • coulombKernel 1 y‖ ≤ _
    rw [norm_smul,mul_comm]
  have h1 : ‖fieldPost1 y‖ ≤ ‖coulombKernel 1 y‖ := by
    unfold fieldPost1
    exact ((ContinuousLinearMap.compL ℝ Pos ℝ Pos).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_compL_le ℝ Pos ℝ Pos)).trans h0)
  have h2 : ‖fieldPost2 y‖ ≤ ‖coulombKernel 1 y‖ := by
    unfold fieldPost2
    exact ((ContinuousLinearMap.compL ℝ Pos (Pos →L[ℝ] ℝ) (Pos →L[ℝ] Pos)).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_compL_le ℝ Pos (Pos →L[ℝ] ℝ) (Pos →L[ℝ] Pos))).trans h1)
  have h3 : ‖fieldPost3 y‖ ≤ ‖coulombKernel 1 y‖ := by
    unfold fieldPost3
    exact ((ContinuousLinearMap.compL ℝ Pos (Pos →L[ℝ] (Pos →L[ℝ] ℝ)) (Pos →L[ℝ] (Pos →L[ℝ] Pos))).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_compL_le ℝ Pos (Pos →L[ℝ] (Pos →L[ℝ] ℝ)) (Pos →L[ℝ] (Pos →L[ℝ] Pos)))).trans h2)
  exact ⟨h0,h1,h2,h3⟩

/-- The actual repulsive field, extended only in time by a clamp, has
the jointly continuous spatial C³ jets required by flow_C3_uniform. -/
noncomputable def clampedField (T pad : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : Pos → Pos :=
  RepulsiveChaos.E f (fieldClamp T pad t)

theorem clampedField_jets {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) :
    let E₀ := clampedField T pad f
    Jet2 E₀ ∧ Jet2 (fun t=>fderiv ℝ (E₀ t)) ∧
      ∀ t n, n≤3 → ∀ x, ‖iteratedFDeriv ℝ n (E₀ t) x‖ ≤ C := by
  let ρ := clampedDensity T pad f
  let ρ₁ := fun t=>fderiv ℝ (ρ t)
  let ρ₂ := fun t=>fderiv ℝ (ρ₁ t)
  let ρ₃ := fun t=>fderiv ℝ (ρ₂ t)
  let D := C*(∫ v : Pos,Real.exp (-(c*‖v‖)))
  have hD : 0≤D := mul_nonneg hf.C_pos.le (integral_nonneg fun _=> (Real.exp_pos _).le)
  obtain ⟨hρ,hρ₁,hb₀,hb₁,hb₂,hb₃⟩ := clampedDensity_jets hf
  let G₀ := fun t x y=>fieldPost0 y (ρ t (x-y))
  let G₁ := fun t x y=>fieldPost1 y (ρ₁ t (x-y))
  let G₂ := fun t x y=>fieldPost2 y (ρ₂ t (x-y))
  let G₃ := fun t x y=>fieldPost3 y (ρ₃ t (x-y))
  obtain ⟨hm₀,hm₁,hm₂,hm₃⟩ := fieldPost_meas
  have env₀ : IntegralEnvelope volume G₀ := field_convolution_envelope ρ hρ.first.joint D c hD hf.c_pos hb₀ fieldPost0 hm₀.aestronglyMeasurable (fun y=>(fieldPost_norm y).1)
  have env₁ : IntegralEnvelope volume G₁ := field_convolution_envelope ρ₁ hρ.first.derivative D c hD hf.c_pos hb₁ fieldPost1 hm₁.aestronglyMeasurable (fun y=>(fieldPost_norm y).2.1)
  have env₂ : IntegralEnvelope volume G₂ := field_convolution_envelope ρ₂ hρ.second.derivative D c hD hf.c_pos hb₂ fieldPost2 hm₂.aestronglyMeasurable (fun y=>(fieldPost_norm y).2.2.1)
  have env₃ : IntegralEnvelope volume G₃ := field_convolution_envelope ρ₃ hρ₁.second.derivative D c hD hf.c_pos hb₃ fieldPost3 hm₃.aestronglyMeasurable (fun y=>(fieldPost_norm y).2.2.2)
  have hd₀ (t : ℝ) (x y : Pos) : HasFDerivAt (fun x=>G₀ t x y) (G₁ t x y) x := by
    have h := (hρ.first.diff t (x-y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    simp only [ContinuousLinearMap.comp_id] at h
    exact (fieldPost0 y).hasFDerivAt.comp x h
  have hd₁ (t : ℝ) (x y : Pos) : HasFDerivAt (fun x=>G₁ t x y) (G₂ t x y) x := by
    have h := (hρ.second.diff t (x-y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    simp only [ContinuousLinearMap.comp_id] at h
    exact (fieldPost1 y).hasFDerivAt.comp x h
  have hd₂ (t : ℝ) (x y : Pos) : HasFDerivAt (fun x=>G₂ t x y) (G₃ t x y) x := by
    have h := (hρ₁.second.diff t (x-y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    simp only [ContinuousLinearMap.comp_id] at h
    exact (fieldPost2 y).hasFDerivAt.comp x h
  obtain ⟨h₀,e₀⟩ := integral_jet_step env₀ env₁ (fun t=>Eventually.of_forall fun y x=>hd₀ t x y)
  obtain ⟨h₁,e₁⟩ := integral_jet_step env₁ env₂ (fun t=>Eventually.of_forall fun y x=>hd₁ t x y)
  obtain ⟨h₂,e₂⟩ := integral_jet_step env₂ env₃ (fun t=>Eventually.of_forall fun y x=>hd₂ t x y)
  let E₀ := fun t x=>∫ y,G₀ t x y
  have he : E₀ = clampedField T pad f := by
    funext t x
    unfold clampedField RepulsiveChaos.E
    rw [selfField_eq_kernelConv]
    unfold E₀ G₀ fieldPost0 ρ clampedDensity
    have hs := integral_sub_left_eq_self (μ:=volume)
      (fun y : Pos=>spatialDensity f (fieldClamp T pad t) (x-y) • coulombKernel 1 y) x
    simpa only [ContinuousLinearMap.flip_apply,ContinuousLinearMap.lsmul_apply,sub_sub_cancel,kernelConv] using hs.symm
  have he₀ : (fun t=>fderiv ℝ (E₀ t)) = fun t x=>∫ y,G₁ t x y := funext fun t=>funext (e₀ t)
  have he₁ : (fun t=>fderiv ℝ (fderiv ℝ (E₀ t))) = fun t x=>∫ y,G₂ t x y := by
    rw [show (fun t=>fderiv ℝ (fderiv ℝ (E₀ t))) = (fun t=>fderiv ℝ ((fun t=>fderiv ℝ (E₀ t)) t)) from rfl,he₀]
    exact funext fun t=>funext (e₁ t)
  have hJ1 : Jet2 E₀ := ⟨h₀,by rw [he₀];exact h₁⟩
  have hJ2 : Jet2 (fun t=>fderiv ℝ (E₀ t)) := ⟨by rw [he₀];exact h₁,by rw [he₁];exact h₂⟩
  refine ⟨by rw [← he];exact hJ1,by rw [← he];exact hJ2,?_⟩
  intro t n hn x
  have ht := fieldClamp_mem hf.T_pos.le hf.pad_pos t
  have hb := hf.field_score_derivatives (fieldClamp T pad t) ht (x,0) n hn
  exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) hb

end ChaosF.Proofs
