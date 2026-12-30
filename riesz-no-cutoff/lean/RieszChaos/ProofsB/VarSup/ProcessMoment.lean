module

public import RieszChaos.ProofsB.I1ZeroEmpiricalAux
public import RieszChaos.ProofsB.AdjointRepDefs
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

/-- The normalized initial empirical sum of the adjoint test representative. -/
noncomputable def varSupAdjointSample {α T : ℝ} {f : ℝ → Phase → ℝ}
    {D : LinearisedData α T f} {φ : ProcessTest f T} (ψ : AdjointRepresentative D φ)
    {n : ℕ} (z : Config n) (t : processTimeInterval T) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ i, ψ.ψ t (z i)

/-- The adjoint propagator preserves centring of the test class. -/
theorem varSup_adjoint_centred {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f) (φ : ProcessTest f T) (t : processTimeInterval T) :
    letI := D.finiteMeasure
    integralCLM₂ (vlasovMeasure f 0) (adjointTestClass D φ t) = 0 := by
  let _ := D.finiteMeasure
  unfold adjointTestClass U_t
  exact (adjoint_preservesAverage_of_fixesConstants
    (D.fixesConstants t (mem_profileTimeInterval_of_mem_processTimeInterval t.2))
    (φ.toLp t)).trans (φ.zero_average t t.2)

private theorem varSup_process_sum_sq {μ : Measure Phase} [IsProbabilityMeasure μ]
    {g : Phase → ℝ} (hg : MemLp g 2 μ) (hmean : (∫ x, g x ∂μ) = 0) (n : ℕ) :
    Integrable (fun z : Config n => (∑ i, g (z i)) ^ 2) (productMeasure μ n) ∧
      (∫ z : Config n, (∑ i, g (z i)) ^ 2 ∂productMeasure μ n) = n * ∫ x, g x ^ 2 ∂μ := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hLp (i : Fin n) : MemLp (fun z : Config n => g (z i)) 2 ν :=
    hg.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i)
  have hsum : MemLp (fun z : Config n => ∑ i, g (z i)) 2 ν :=
    memLp_finsetSum Finset.univ (fun i _ => hLp i)
  have hsumMean : (∫ z : Config n, ∑ i, g (z i) ∂ν) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hLp i).integrable (by norm_num))]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) hg.aestronglyMeasurable).trans hmean
  refine ⟨hsum.integrable_sq, ?_⟩
  have hvar := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => g) (fun _ => hg)
  simp only [variance_eq_integral hg.aemeasurable, hmean, sub_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hvar
  have he : (∑ i : Fin n, fun z : Config n => g (z i)) = fun z => ∑ i, g (z i) :=
    funext fun z => Finset.sum_apply z _ _
  rw [he] at hvar
  change variance (fun z : Config n => ∑ i, g (z i)) ν = _ at hvar
  rw [variance_eq_integral hsum.aemeasurable, hsumMean] at hvar
  simpa only [sub_zero, ν, productMeasure] using hvar

/-- Uniform second-moment control for increments of the normalized adjoint
empirical test, from its Lipschitz bound in the one-particle Hilbert space. -/
theorem varSup_adjoint_moment {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedData α T f) (φ : ProcessTest f T)
    (ψ : AdjointRepresentative D φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (s t : processTimeInterval T),
      Integrable (fun z : Config n => (varSupAdjointSample ψ z t - varSupAdjointSample ψ z s)^2)
        (initialProductLaw (f 0) n) ∧
      (∫ z : Config n, (varSupAdjointSample ψ z t - varSupAdjointSample ψ z s)^2
        ∂initialProductLaw (f 0) n) ≤ L * dist s t ^ 2 := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨L, hL₀, hL⟩ := RieszChaos.I1.adjointTestClass_lipschitz D hf.hT.le φ
  refine ⟨L^2, sq_nonneg _, fun n s t => ?_⟩
  let μ := vlasovMeasure f 0
  let x : Lp ℝ 2 μ := adjointTestClass D φ t - adjointTestClass D φ s
  let g (w : Phase) := ψ.ψ t w - ψ.ψ s w
  have he : g =ᵐ[μ] x := by
    filter_upwards [ψ.ae_eq t t.2, ψ.ae_eq s s.2,
      Lp.coeFn_sub (adjointTestClass D φ t) (adjointTestClass D φ s)] with w hwt hws hw
    change ψ.ψ t w - ψ.ψ s w = (adjointTestClass D φ t - adjointTestClass D φ s : Lp ℝ 2 μ) w
    rw [hw]
    exact congrArg₂ Sub.sub hwt hws
  have hg : MemLp g 2 μ := (Lp.memLp x).ae_eq he.symm
  have hmean : (∫ w, g w ∂μ) = 0 := by
    rw [integral_congr_ae he, ← integralCLM₂_apply]
    change integralCLM₂ μ (adjointTestClass D φ t - adjointTestClass D φ s) = 0
    rw [map_sub, varSup_adjoint_centred D φ t, varSup_adjoint_centred D φ s, sub_zero]
  have hsq : (∫ w, g w ^ 2 ∂μ) = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with w hw
    rw [hw, RCLike.inner_apply]
    simp [sq]
  have hformula (z : Config n) :
      (varSupAdjointSample ψ z t - varSupAdjointSample ψ z s)^2 =
        (Real.sqrt n)⁻¹ ^ 2 * (∑ i, g (z i))^2 := by
    rw [varSupAdjointSample, varSupAdjointSample, ← mul_sub, ← Finset.sum_sub_distrib, mul_pow]
  obtain ⟨hi, hint⟩ := varSup_process_sum_sq hg hmean n
  simp_rw [hformula]
  change Integrable _ (productMeasure μ n) ∧ (∫ z : Config n, _ ∂productMeasure μ n) ≤ _
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, hint, hsq]
  by_cases hn : n = 0
  · simp [hn, mul_nonneg (sq_nonneg L) (sq_nonneg (dist s t))]
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hscale : (Real.sqrt n)⁻¹ ^ 2 * n = 1 := by
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), inv_mul_cancel₀ hn']
    rw [← mul_assoc, hscale, one_mul, ← mul_pow]
    have hx : ‖x‖ ≤ L * dist s t := by
      rw [dist_comm s t]
      exact hL s s.2 t t.2
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2

end RieszChaos.ProofsB
