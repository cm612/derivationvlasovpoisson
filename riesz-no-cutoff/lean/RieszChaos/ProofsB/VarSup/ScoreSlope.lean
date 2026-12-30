module

public import RieszChaos.ProofsB.VarSup.LocalOperator
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A vanishing field difference needs only continuity of the velocity score -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Topology

/-- In the log-characteristic equation, differentiate under time by
dominated convergence of the *single* reference difference quotient.
No mixed parameter/velocity derivative of the score is required for
this identification step. -/
theorem varSup_log_parameter_slope {t a : ℝ} (ht : 0≤t)
    (L₀ L : ℝ→ℝ) (b₀ : ℝ) (hL₀ : HasDerivAt L₀ b₀ a)
    (Ψ E : ℝ→ℝ→Pos) (E' : ℝ→Pos)
    (hE : ∀ s∈Ioc 0 t,E a s=0)
    (hΨ : ∀ s∈Ioc 0 t,ContinuousAt (fun η=>Ψ η s) a)
    (hE' : ∀ s∈Ioc 0 t,HasDerivAt (fun η=>E η s) (E' s) a)
    {U : Set ℝ} (hU : U∈𝓝 a)
    (hi : ∀ η∈U,IntegrableOn (fun s=>inner ℝ (Ψ η s) (E η s)) (Ioc 0 t))
    (A : ℝ→ℝ) (hA : IntegrableOn A (Ioc 0 t))
    (hbound : ∀ η∈U,∀ s∈Ioc 0 t,
      |inner ℝ (Ψ η s) ((η-a)⁻¹ • E η s)| ≤ A s)
    (hL : ∀ η∈U,L η=L₀ η+∫ s in (0:ℝ)..t,inner ℝ (Ψ η s) (E η s)) :
    HasDerivAt L (b₀+∫ s in (0:ℝ)..t,inner ℝ (Ψ a s) (E' s)) a := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  let J (η s : ℝ) := inner ℝ (Ψ η s) (E η s)
  let V (η s : ℝ) := inner ℝ (Ψ η s) ((η-a)⁻¹ • E η s)
  have hμ : ∀ᵐ s ∂μ,s∈Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have ha : a∈U := mem_of_mem_nhds hU
  have hU' : ∀ᶠ η in 𝓝[≠] a,η∈U := nhdsWithin_le_nhds hU
  have hz : J a=ᵐ[μ] fun _=>0 := hμ.mono fun s hs=>by simp only [J,hE s hs,inner_zero_right]
  have hEq (η : ℝ) : V η = fun s=>(η-a)⁻¹*J η s := by
    funext s
    simp only [V,J,real_inner_smul_right]
  have hm : ∀ᶠ η in 𝓝[≠] a,AEStronglyMeasurable (V η) μ := by
    filter_upwards [hU'] with η hη
    rw [hEq]
    exact ((hi η hη).const_mul _).aestronglyMeasurable
  have hb : ∀ᶠ η in 𝓝[≠] a,∀ᵐ s ∂μ, ‖V η s‖≤A s := by
    filter_upwards [hU'] with η hη
    exact hμ.mono fun s hs=>by simpa only [Real.norm_eq_abs,V] using hbound η hη s hs
  have hv : ∀ᵐ s ∂μ,Tendsto (fun η=>V η s) (𝓝[≠] a) (𝓝 (inner ℝ (Ψ a s) (E' s))) := by
    filter_upwards [hμ] with s hs
    have HE := (hE' s hs).tendsto_slope
    have hF : slope (fun η=>E η s) a = fun η => (η-a)⁻¹ • E η s := by
      funext η
      rw [slope_def_module]
      change (η-a)⁻¹ • (E η s-E a s) = _
      rw [hE s hs,sub_zero]
    rw [hF] at HE
    exact ((hΨ s hs).mono_left nhdsWithin_le_nhds).inner HE
  have HD := tendsto_integral_filter_of_dominated_convergence (F:=V) A hm hb hA hv
  have he : (fun η=>∫ s,V η s ∂μ) =
      slope (fun η=>∫ s,J η s ∂μ) a := by
    funext η
    rw [hEq,integral_const_mul,slope_def_field]
    have hn : (∫ s,J a s ∂μ)=0 := by rw [integral_congr_ae hz,integral_zero]
    rw [hn,sub_zero,div_eq_inv_mul]
  rw [he] at HD
  have hI := hasDerivAt_iff_tendsto_slope.mpr HD
  rw [intervalIntegral.integral_of_le ht]
  refine (hL₀.add hI).congr_of_eventuallyEq ?_
  filter_upwards [hU] with η hη
  change L η=L₀ η+∫ s,J η s ∂μ
  simpa only [J,μ,intervalIntegral.integral_of_le ht] using hL η hη

theorem varSup_density_integral {f : ℝ → Phase → ℝ} {t : ℝ}
    (hp : ∀ z,0≤f t z) (hm : Measurable (f t)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hp z)]

theorem varSup_frame_embedding {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) : MeasurableEmbedding (Φ t 0) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    Set.mem_Icc.2 ⟨le_rfl, (Set.mem_Icc.1 ht).1.trans (Set.mem_Icc.1 ht).2⟩
  have hid := hframe.characteristics.identity
  have hcomp := hframe.characteristics.composition
  have hleft : ∀ z, Φ 0 t (Φ t 0 z) = z := fun z => by
    rw [hcomp 0 h0 t ht 0 h0 z, hid 0 h0 z]
  have hright : ∀ w, Φ t 0 (Φ 0 t w) = w := fun w => by
    rw [hcomp t ht 0 h0 t ht w, hid t ht w]
  have hrange : Set.range (Φ t 0) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨Φ 0 t w, hright w⟩
  have emb : MeasurableEmbedding (Φ t 0) :=
    MeasurableEmbedding.of_measurable_inverse (hframe.pushes_measure t ht).measurable
      (by rw [hrange]; exact MeasurableSet.univ)
      (hframe.pushes_measure_backward t ht).measurable hleft
  exact emb

theorem varSup_centered_parameter_row {α t : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hm : MeasurePreserving (Φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t))
    (hemb : MeasurableEmbedding (Φ t 0)) (hp : ∀ z,0<f t z) (hfm : Measurable (f t)) (g : Phase→ℝ) (z : Phase)
    (hg : Integrable g) (hzero : (∫ p,g p)=0)
    (hK : Integrable (fun p : Phase=>g p • rieszKernel α ((Φ t 0 z).1-p.1))) :
    (∫ p,pulledBackKernel α f Φ t z p * (g (Φ t 0 p)/f t (Φ t 0 p))
      ∂(vlasovMeasure f 0)) =
      inner ℝ (velocityScore f t (Φ t 0 z))
        (∫ p : Phase,g p • rieszKernel α ((Φ t 0 z).1-p.1)) := by
  let q₀ := Φ t 0 z
  let A := velocityScore f t q₀
  let K (p : Phase) := rieszKernel α (q₀.1-p.1)
  let E := rieszField α f t q₀.1
  let F (q : Phase) := linearisedKernel α f t q₀ q * (g q/f t q)
  change (∫ p,F (Φ t 0 p) ∂(vlasovMeasure f 0)) = _
  rw [hm.integral_comp hemb F,varSup_density_integral (fun z=>(hp z).le) hfm]
  have he (p : Phase) : f t p • F p = inner ℝ A (g p • (K p-E)) := by
    have hpos := (hp p).ne'
    change f t p * (inner ℝ A (K p-E)*(g p/f t p)) = _
    rw [real_inner_smul_right]
    field_simp
  simp_rw [he]
  let L : Pos→L[ℝ]ℝ := innerSL ℝ A
  change (∫ p,L (g p • (K p-E))) = L (∫ p,g p • K p)
  have hi : Integrable (fun p=>g p • (K p-E)) := by
    simp_rw [smul_sub]
    exact hK.sub (hg.smul_const E)
  rw [L.integral_comp_comm hi]
  simp_rw [smul_sub]
  rw [integral_sub hK (hg.smul_const E),integral_smul_const,hzero,zero_smul,sub_zero]


end RieszChaos.ProofsB
