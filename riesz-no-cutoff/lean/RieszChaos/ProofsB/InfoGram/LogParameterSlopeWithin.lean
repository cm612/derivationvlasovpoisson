module

public import RieszChaos.ProofsB.InfoGram.LogParameterIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A vanishing field difference needs only continuity of the velocity score -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Topology

/-- In the log-characteristic equation, differentiate under time by
dominated convergence of the *single* reference difference quotient on the actual segment.
No mixed parameter/velocity derivative of the score is required for
this identification step. -/
theorem infoGram_log_parameter_slope_within {t a : ℝ} (ht : 0≤t)
    (L₀ L : ℝ→ℝ) (b₀ : ℝ) {U : Set ℝ} (ha : a∈U) (hL₀ : HasDerivWithinAt L₀ b₀ U a)
    (Ψ E : ℝ→ℝ→Pos) (E' : ℝ→Pos)
    (hE : ∀ s∈Ioc 0 t,E a s=0)
    (hΨ : ∀ s∈Ioc 0 t,ContinuousWithinAt (fun η=>Ψ η s) U a)
    (hE' : ∀ s∈Ioc 0 t,HasDerivWithinAt (fun η=>E η s) (E' s) U a)
    (hi : ∀ η∈U,IntegrableOn (fun s=>inner ℝ (Ψ η s) (E η s)) (Ioc 0 t))
    (A : ℝ→ℝ) (hA : IntegrableOn A (Ioc 0 t))
    (hbound : ∀ η∈U,∀ s∈Ioc 0 t,
      |inner ℝ (Ψ η s) ((η-a)⁻¹ • E η s)| ≤ A s)
    (hL : ∀ η∈U,L η=L₀ η+∫ s in (0:ℝ)..t,inner ℝ (Ψ η s) (E η s)) :
    HasDerivWithinAt L (b₀+∫ s in (0:ℝ)..t,inner ℝ (Ψ a s) (E' s)) U a := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  let J (η s : ℝ) := inner ℝ (Ψ η s) (E η s)
  let V (η s : ℝ) := inner ℝ (Ψ η s) ((η-a)⁻¹ • E η s)
  have hμ : ∀ᵐ s ∂μ,s∈Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hU' : ∀ᶠ η in 𝓝[U \ {a}] a,η∈U :=
    (show ∀ᶠ η in 𝓝[U \ {a}] a,η∈U \ {a} from self_mem_nhdsWithin).mono fun _ h=>h.1
  have hz : J a=ᵐ[μ] fun _=>0 := hμ.mono fun s hs=>by simp only [J,hE s hs,inner_zero_right]
  have hEq (η : ℝ) : V η = fun s=>(η-a)⁻¹*J η s := by
    funext s
    simp only [V,J,real_inner_smul_right]
  have hm : ∀ᶠ η in 𝓝[U \ {a}] a,AEStronglyMeasurable (V η) μ := by
    filter_upwards [hU'] with η hη
    rw [hEq]
    exact ((hi η hη).const_mul _).aestronglyMeasurable
  have hb : ∀ᶠ η in 𝓝[U \ {a}] a,∀ᵐ s ∂μ, ‖V η s‖≤A s := by
    filter_upwards [hU'] with η hη
    exact hμ.mono fun s hs=>by simpa only [Real.norm_eq_abs,V] using hbound η hη s hs
  have hv : ∀ᵐ s ∂μ,Tendsto (fun η=>V η s) (𝓝[U \ {a}] a) (𝓝 (inner ℝ (Ψ a s) (E' s))) := by
    filter_upwards [hμ] with s hs
    have HE := hasDerivWithinAt_iff_tendsto_slope.mp (hE' s hs)
    have hF : slope (fun η=>E η s) a = fun η => (η-a)⁻¹ • E η s := by
      funext η
      rw [slope_def_module]
      change (η-a)⁻¹ • (E η s-E a s) = _
      rw [hE s hs,sub_zero]
    rw [hF] at HE
    exact ((hΨ s hs).mono_left (nhdsWithin_mono a diff_subset)).inner HE
  have HD := tendsto_integral_filter_of_dominated_convergence (F:=V) A hm hb hA hv
  have he : (fun η=>∫ s,V η s ∂μ) =
      slope (fun η=>∫ s,J η s ∂μ) a := by
    funext η
    rw [hEq,integral_const_mul,slope_def_field]
    have hn : (∫ s,J a s ∂μ)=0 := by rw [integral_congr_ae hz,integral_zero]
    rw [hn,sub_zero,div_eq_inv_mul]
  rw [he] at HD
  have hI := hasDerivWithinAt_iff_tendsto_slope.mpr HD
  rw [intervalIntegral.integral_of_le ht]
  refine (hL₀.add hI).congr_of_mem ?_ ha
  intro η hη
  change L η=L₀ η+∫ s,J η s ∂μ
  simpa only [J,μ,intervalIntegral.integral_of_le ht] using hL η hη

end RieszChaos.ProofsB
