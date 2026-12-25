module
public import RieszChaos.ProofsB.InfoData.PerturbCompleteExistence
public import RieszChaos.ProofsB.InfoData.PerturbInitialParamAll

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff

/-- Pointwise log-difference controls the difference of actual
Coulomb fields linearly, for two positive probability densities with
a common bounded spatial density. No exponential sensitivity factor. -/
theorem w1_field_log_stability {f g : ℝ→Phase→ℝ} {T t R P : ℝ}
    (ht : t∈fixedTimeInterval T) (hR : 0≤R) (hP : 0≤P)
    (hf : IsFixedClassicalVlasovOn 2 T f) (hg : IsFixedClassicalVlasovOn 2 T g)
    (hfp : ∀ z,0<f t z) (hgp : ∀ z,0<g t z)
    (hfm : ∫ z,f t z=1) (hgm : ∫ z,g t z=1)
    (hρf : ∀ x,|RieszChaos.spatialDensity f t x|≤R)
    (hρg : ∀ x,|RieszChaos.spatialDensity g t x|≤R)
    (hlog : ∀ z,|Real.log (f t z)-Real.log (g t z)|≤P) :
    ∀ x,‖rieszField 2 f t x-rieszField 2 g t x‖≤(8*Real.pi*R+2)*P := by
  let ρf := RieszChaos.spatialDensity f t
  let ρg := RieszChaos.spatialDensity g t
  let Δ := fun y=>ρf y-ρg y
  have hρfi : Integrable ρf := (hf.integrable t ht).integral_prod_left
  have hρgi : Integrable ρg := (hg.integrable t ht).integral_prod_left
  have hρf1 : ∫ x,ρf x=1 := by
    unfold ρf RieszChaos.spatialDensity
    rw [←integral_prod _ (hf.integrable t ht)]
    exact hfm
  have hρg1 : ∫ x,ρg x=1 := by
    unfold ρg RieszChaos.spatialDensity
    rw [←integral_prod _ (hg.integrable t ht)]
    exact hgm
  have hρfp (x : Pos) : 0≤ρf x := integral_nonneg fun v=>(hfp (x,v)).le
  have hρgp (x : Pos) : 0≤ρg x := integral_nonneg fun v=>(hgp (x,v)).le
  have hpt (z : Phase) : |f t z-g t z|≤P*(f t z+g t z) := by
    exact (w1_abs_sub_le_log_mul_sum (hfp z) (hgp z)).trans
      ((mul_le_mul_of_nonneg_left (hlog z) (by linarith [hfp z,hgp z])).trans_eq (mul_comm _ _))
  have hΔpt (x : Pos) : |Δ x|≤P*(ρf x+ρg x) := by
    unfold Δ ρf ρg RieszChaos.spatialDensity
    rw [←integral_sub (hf.spatialDensity_integrable t ht x) (hg.spatialDensity_integrable t ht x),
      ←integral_add (hf.spatialDensity_integrable t ht x) (hg.spatialDensity_integrable t ht x),
      ←integral_const_mul,←Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (((hf.spatialDensity_integrable t ht x).add
      (hg.spatialDensity_integrable t ht x)).const_mul P)
      (ae_of_all _ fun v=>by rw [Real.norm_eq_abs]; exact hpt (x,v))
  have hΔsup (x : Pos) : |Δ x|≤2*R*P := by
    have h₁ := (le_abs_self (ρf x)).trans (hρf x)
    have h₂ := (le_abs_self (ρg x)).trans (hρg x)
    exact (hΔpt x).trans (by nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hP])
  have hΔi : Integrable Δ := hρfi.sub hρgi
  have hΔ1 : ∫ y,|Δ y|≤2*P := by
    calc
      _ ≤ ∫ y,P*(ρf y+ρg y) := integral_mono hΔi.abs ((hρfi.add hρgi).const_mul _) hΔpt
      _ = _ := by rw [integral_const_mul,integral_add hρfi hρgi,hρf1,hρg1]; ring
  intro x
  have he : rieszField 2 f t x-rieszField 2 g t x=kernelConv 1 Δ x := by
    rw [w1_riesz_coulomb_field,w1_riesz_coulomb_field,selfField_eq_kernelConv,selfField_eq_kernelConv]
    unfold kernelConv
    change (∫ y,ρf y • CoulombCutoff.coulombKernel 1 (x-y))-(∫ y,ρg y • CoulombCutoff.coulombKernel 1 (x-y))= _
    rw [←integral_sub (integrable_kernelConv_integrand 1 hρfi hρf x)
      (integrable_kernelConv_integrand 1 hρgi hρg x)]
    congr 1
    funext y
    rw [show Δ y=ρf y-ρg y from rfl,sub_smul]
  rw [he]
  have hk := norm_kernelConv_le_one 1 hΔi hΔsup x
  rw [abs_one,one_mul] at hk
  exact hk.trans (by nlinarith [Real.pi_pos])

/-- Actual initial log-density is uniformly Lipschitz in the
active parameter, at the stronger m³ scale. -/
theorem w1_initial_log_parameter_lipschitz (M : ℕ) (C : ℕ→ℝ) :
    ∃ D : ℝ,0<D ∧ ∀ (L : ℝ) (m ell : ℕ) (a : ℝ) (B : Phase→ℝ)
      (h : Fin ell→Phase→ℝ),W1PerturbInput M m ell a C B h →
      ∀ η∈doubledParameterBox a ell,∀ ξ∈doubledParameterBox a ell,∀ z,
        |Real.log (w1PerturbDatum L B h η z)-Real.log (w1PerturbDatum L B h ξ z)|≤
        D*(m:ℝ)^3*‖η-ξ‖ := by
  obtain ⟨D,hD,hlog⟩ := w1_perturb_initial_param_opnorm (M:=M) C 1
  refine ⟨D,hD,?_⟩
  intro L m ell a B h H η hη ξ hξ z
  let s := doubledParameterBox a ell
  have hs : Convex ℝ s := by
    have he : s=⋂ i : Fin ell,(EuclideanSpace.proj (𝕜:=ℝ) i) ⁻¹' Icc (-(2*a)) (2*a) := by
      ext η
      simp only [s,doubledParameterBox,mem_ofPred_eq,mem_iInter,Set.mem_preimage,Set.mem_Icc,abs_le]
      rfl
    rw [he]
    exact convex_iInter fun i=>(convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj (𝕜:=ℝ) i).toLinearMap
  obtain ⟨hc,hb⟩ := hlog L m ell a B h H z
  have hu := w1_doubled_uniqueDiff H.a_pos ell
  rw [←Real.norm_eq_abs]
  refine hs.norm_image_sub_le_of_norm_fderivWithin_le (hc.differentiableOn (by norm_num))
    (fun x hx=>?_) hξ hη
  have hh := hb 1 le_rfl le_rfl x hx
  rw [norm_iteratedFDerivWithin_one _ (hu x hx)] at hh
  simpa using hh

end RieszChaos.ProofsB
