module

public import RieszChaos.ProofsB.InfoGram.ScoreBochnerBridge

/-! # Fubini's integrability follows from the time-integrable L² operator action -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped RealInnerProductSpace

private theorem infoGram_L2_abs_pair (μ : Measure Phase) (A B : Lp ℝ 2 μ) :
    (∫ p,‖(A:Phase→ℝ) p*(B:Phase→ℝ) p‖ ∂μ) ≤ ‖A‖*‖B‖ := by
  let hA := (Lp.memLp A).norm
  let hB := (Lp.memLp B).norm
  let A' := hA.toLp (fun p=>‖(A:Phase→ℝ) p‖)
  let B' := hB.toLp (fun p=>‖(B:Phase→ℝ) p‖)
  have hnorm (V : Lp ℝ 2 μ) : ‖(Lp.memLp V).norm.toLp (fun p=>‖(V:Phase→ℝ) p‖)‖=‖V‖ := by
    rw [Lp.norm_toLp,Lp.norm_def,eLpNorm_norm _ (Lp.memLp V).aestronglyMeasurable]
  have h := abs_real_inner_le_norm A' B'
  have he : inner ℝ A' B' = ∫ p,‖(A:Phase→ℝ) p*(B:Phase→ℝ) p‖ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp,hB.coeFn_toLp] with p ha hb
    simp only [A',B',RCLike.inner_apply,conj_trivial,ha,hb,norm_mul,mul_comm]
  rw [he,abs_of_nonneg (integral_nonneg fun _=>norm_nonneg _)] at h
  exact h.trans_eq (congrArg₂ (· * ·) (hnorm A) (hnorm B))

/-- The Fubini premise of the Bochner bridge can be discharged by joint
measurability of the chosen row representative, Hölder in phase and
ordinary Bochner integrability in time. -/
theorem infoGram_bochner_product_integrable (μ : Measure Phase) [SFinite μ]
    (ν : Measure ℝ) [SFinite ν] (P : ℝ→Lp ℝ 2 μ) (K : ℝ→Phase→ℝ)
    (hP : Integrable P ν)
    (hK : ∀ᵐ s ∂ν,(P s : Phase→ℝ)=ᵐ[μ] K s)
    (hMeas : AEStronglyMeasurable (fun p : ℝ×Phase=>K p.1 p.2) (ν.prod μ))
    (ψ : Lp ℝ 2 μ) :
    Integrable (fun p : Phase×ℝ => (ψ:Phase→ℝ) p.1*K p.2 p.1) (μ.prod ν) := by
  let F (p : ℝ×Phase) := (ψ:Phase→ℝ) p.2*K p.1 p.2
  have hψ : AEStronglyMeasurable (fun p : ℝ×Phase => (ψ:Phase→ℝ) p.2) (ν.prod μ) := by
    have h := (Lp.memLp ψ).aestronglyMeasurable
    exact h.comp_snd
  have hM : AEStronglyMeasurable F (ν.prod μ) := hψ.mul hMeas
  have hi : Integrable F (ν.prod μ) := by
    rw [integrable_prod_iff hM]
    constructor
    · filter_upwards [hK] with s h
      have hI := (Lp.memLp ψ).integrable_mul (Lp.memLp (P s))
      apply hI.congr
      filter_upwards [h] with p hp
      exact congrArg (fun b=>(ψ:Phase→ℝ) p*b) hp
    · refine (hP.norm.const_mul ‖ψ‖).mono' (hM.norm.integral_prod_right') ?_
      filter_upwards [hK] with s h
      have he : (∫ p,‖F (s,p)‖ ∂μ) = ∫ p,‖(ψ:Phase→ℝ) p*(P s:Phase→ℝ) p‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [h] with p hp
        exact congrArg (fun b=>‖(ψ:Phase→ℝ) p*b‖) hp.symm
      rw [he,Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
      exact infoGram_L2_abs_pair μ ψ (P s)
  exact hi.swap

end RieszChaos.ProofsB
