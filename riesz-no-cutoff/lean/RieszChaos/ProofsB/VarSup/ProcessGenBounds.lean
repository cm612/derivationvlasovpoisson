module

public import RieszChaos.ProofsB.VarSup.ProcessDysonLip
public import RieszChaos.ProofsB.VarSup.ProcessTestLip
public import RieszChaos.ProofsB.VarSup.ProcessParamDeriv

/-! # Regularity estimates for the integrand of the adjoint equation (TeX 648–666) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The source in the transported coordinates. -/
noncomputable def varSupDysonSource (D : LinearisedData α T f) (φ : ProcessTest f T)
    (t r : ℝ) : Phase → ℝ :=
  genAct α f D.Φ r (dysonSol α f D.Φ φ t r)

/-- Value and derivative estimates at a single terminal time and on
differences, uniformly in the common running time. -/
structure VarSupSourceBounds (H : ℝ → ℝ → Phase → ℝ) (T : ℝ) where
  B : ℝ
  L : ℝ
  hB : 0 ≤ B
  hL : 0 ≤ L
  cont : ∀ t ∈ processTimeInterval T, ContinuousOn (Function.uncurry (H t))
    (processTimeInterval T ×ˢ (univ : Set Phase))
  cd : ∀ t ∈ processTimeInterval T, ∀ r ∈ processTimeInterval T, ContDiff ℝ 1 (H t r)
  bound : ∀ t ∈ processTimeInterval T, ∀ r ∈ processTimeInterval T, ∀ z,
    |H t r z| ≤ B ∧ ‖fderiv ℝ (H t r) z‖ ≤ B
  inc : ∀ u ∈ processTimeInterval T, ∀ v ∈ processTimeInterval T,
    ∀ s ∈ processTimeInterval T, s ≤ u → s ≤ v → ∀ z,
      |H u s z - H v s z| ≤ L * dist u v ∧
        ‖fderiv ℝ (H u s) z - fderiv ℝ (H v s) z‖ ≤ L * dist u v

theorem varSup_dyson_source_bounds (hf : BaseProfile α T f) (h1 : 1 < α)
    (hm : α ≤ maxSubcriticalAlpha) (D : LinearisedData α T f) (φ : ProcessTest f T)
    (hg : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ processTimeInterval T, ∀ (g : Phase → ℝ),
      Continuous g → ∀ A : ℝ, 0 ≤ A → (∀ z, |g z| ≤ A) →
        ContDiff ℝ 1 (genAct α f D.Φ s g) ∧
        ∀ z, ‖fderiv ℝ (genAct α f D.Φ s g) z‖ ≤ M * A) :
    Nonempty (VarSupSourceBounds (varSupDysonSource D φ) T) := by
  let S := dysonSol α f D.Φ φ
  let H := varSupDysonSource D φ
  have hα := isRieszExponent_of_le_maxSubcriticalAlpha h1 hm
  obtain ⟨M,hM,hg⟩ := hg
  obtain ⟨N,hN,hn⟩ := genAct_bound_uniform hf.toC2 hα D.frame
  obtain ⟨B,hB,hb⟩ := dysonSol_bound hf h1 hm D.frame φ
  obtain ⟨L,hL,hl⟩ := varSup_dyson_lip hf h1 hm D φ
  have hc (t : ℝ) (ht : t ∈ processTimeInterval T) (s : ℝ) (hs : s ∈ processTimeInterval T) :
      Continuous (S t s) :=
    (dysonSol_continuous hf h1 hm D.frame φ).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)) (fun _ => ⟨ht,hs,mem_univ _⟩)
  have hd (t : ℝ) (ht : t ∈ processTimeInterval T) (s : ℝ) (hs : s ∈ processTimeInterval T) :=
    hg s hs _ (hc t ht s hs) B hB (hb t ht s hs)
  refine ⟨⟨max M N * B,max M N * L,by positivity,by positivity,?_,
    fun t ht s hs => (hd t ht s hs).1,?_,?_⟩⟩
  · intro t ht
    exact (dysonFullIntegrand_continuous hf h1 hm D.frame φ).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨ht,h⟩)
  · intro t ht s hs z
    have h := hn _ B hB (hb t ht s hs) s (mem_profileTimeInterval_of_mem_processTimeInterval hs) z
    rw [Real.norm_eq_abs] at h
    exact ⟨h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB),
      ((hd t ht s hs).2 z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)⟩
  intro u hu v hv s hs hsu hsv z
  have hs' := mem_profileTimeInterval_of_mem_processTimeInterval hs
  let a := fun z => S u s z - S v s z
  have ha : Continuous a := (hc u hu s hs).sub (hc v hv s hs)
  have hL' : 0 ≤ L * dist u v := by positivity
  have hsub : genAct α f D.Φ s a = H u s - H v s :=
    funext (genAct_sub hf hα D.frame hs' hB hB (hc u hu s hs) (hc v hv s hs)
      (hb u hu s hs) (hb v hv s hs))
  have hval := hn a _ hL' (hl u hu v hv s hs hsu hsv) s hs' z
  have hder := (hg s hs a ha _ hL' (hl u hu v hv s hs hsu hsv)).2 z
  rw [hsub,Pi.sub_apply,Real.norm_eq_abs] at hval
  have hu' : DifferentiableAt ℝ (H u s) z := (hd u hu s hs).1.differentiable (by simp) z
  have hv' : DifferentiableAt ℝ (H v s) z := (hd v hv s hs).1.differentiable (by simp) z
  rw [hsub,fderiv_sub hu' hv'] at hder
  rw [mul_assoc]
  exact ⟨hval.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL'),
    hder.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL')⟩

end RieszChaos.ProofsB
