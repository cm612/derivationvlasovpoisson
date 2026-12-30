module

public import RieszChaos.ProofsB.ZeroSub.ZscSpectralKernel
public import RieszChaos.ProofsB.ZeroSub.ZscLiftCompare
public import RieszChaos.ProofsB.Lead.KrnA
public import RieszChaos.Proofs.PulledBackContinuity2

/-! # Reference lifted norm from the spectral and regularized operator norms -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

theorem zsc_lift_operator_norm {g : Phase → ℝ} {K : Phase → Phase → ℝ}
    (hg : Measurable g) (hn : ∀ z, 0 ≤ g z) (hm : Measurable (Function.uncurry K))
    [IsProbabilityMeasure (oneParticleMeasure g)]
    (hK : IsHilbertSchmidtKernel (oneParticleMeasure g) K)
    {U : Lp ℝ 2 (oneParticleMeasure g) →L[ℝ] Lp ℝ 2 (oneParticleMeasure g)}
    (hU : RepresentsIntegralOperator K U) (hh : IsHilbertSchmidt U) :
    eLpNorm (zsbLift g K) 2 volume = ENNReal.ofReal (hsNorm U hh) := by
  let μ := oneParticleMeasure g
  rw [← zsc_lift_norm hg hn hm,
    eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) hm.aestronglyMeasurable,
    eLpNorm', ENNReal.toReal_ofNat]
  have he : (∫⁻ p, ‖Function.uncurry K p‖ₑ ^ (2 : ℝ) ∂μ.prod μ) =
      ENNReal.ofReal (∫ p, (K p.1 p.2)^2 ∂μ.prod μ) := by
    calc
      _ = ∫⁻ p : Phase × Phase, ENNReal.ofReal (Function.uncurry K p ^ 2) ∂μ.prod μ := by
        apply lintegral_congr
        intro p
        rw [ENNReal.rpow_ofNat, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          Real.norm_eq_abs, sq_abs]
      _ = _ := (ofReal_integral_eq_lintegral_ofReal hK.integrable_sq
        (Eventually.of_forall fun p => sq_nonneg (K p.1 p.2))).symm
  change (∫⁻ p, ‖Function.uncurry K p‖ₑ ^ (2 : ℝ) ∂μ.prod μ) ^ (1 / 2 : ℝ) = _
  rw [he, ← krn_hsNorm_sq_eq hK hU hh, ENNReal.ofReal_pow (hsNorm_nonneg _ _),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem zsc_reference_kernel_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (D : LinearisedData α T f)
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t))
    (t : processTimeInterval T) (k : ℕ) {χ : ℝ → ℝ} {R : ℝ}
    (Q : ZsbBackwardData D f χ R)
    (hm : Measurable (Function.uncurry (Q.P 0 t)))
    (h₂ : IsHilbertSchmidtKernel (vlasovMeasure f 0) (Q.P 0 t))
    (hs : IsHilbertSchmidt (A_t_R Q.UR t - A_t D.Ufam t)) :
    eLpNorm (zsbLift (f 0) (fun x y => - Q.P 0 t x y - zsc_spectral_kernel D rs t k x y)) 2 volume ≤
      ENNReal.ofReal (hsNorm _ hs + hsNorm _ (Proofs.hl_isHilbertSchmidt_sub
        (I1.isHilbertSchmidt_of_hasSpectralResolution (zsc_res D rs t))
        (I1.truncOp_isHilbertSchmidt (zsc_res D rs t) k))) := by
  let μ := vlasovMeasure f 0
  let _ : IsProbabilityMeasure (oneParticleMeasure (f 0)) :=
    hf.isProbabilityMeasure_vlasovMeasure_zero
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure_zero
  let V := I1.truncOp (zsc_res D rs t) k
  let U := A_t_R Q.UR t
  let A := A_t D.Ufam t
  let htr : IsHilbertSchmidt (A - V) :=
    Proofs.hl_isHilbertSchmidt_sub (I1.isHilbertSchmidt_of_hasSpectralResolution (zsc_res D rs t))
      (I1.truncOp_isHilbertSchmidt (zsc_res D rs t) k)
  have he : (U - A) + (A - V) = U - V := by abel
  have hsum := Proofs.hl_isHilbertSchmidt_add hs htr
  have hUV : IsHilbertSchmidt (U - V) := he ▸ hsum
  have hnorm : hsNorm (U - V) hUV ≤ hsNorm _ hs + hsNorm _ htr := by
    simpa only [← he] using hsNorm_add_le hs htr hsum
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  have hK : IsHilbertSchmidtKernel μ (fun x y => -Q.P 0 t x y) := h₂.neg
  have hJ := zsc_spectral_kernel_mem D rs t k
  have hr : RepresentsIntegralOperator (fun x y => -Q.P 0 t x y - zsc_spectral_kernel D rs t k x y)
      (U - V) :=
    Proofs.pr_represent_sub (krn_represents_neg (Q.represents 0 h0 t ht))
      (zsc_spectral_kernel_rep D rs t k) (krn_section_integrable hK) (krn_section_integrable hJ)
  have hj : Measurable (Function.uncurry (zsc_spectral_kernel D rs t k)) := by
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((((Lp.stronglyMeasurable ((zsc_res D rs t).b i)).measurable).comp measurable_fst).mul
        (((Lp.stronglyMeasurable ((zsc_res D rs t).b i)).measurable).comp measurable_snd))
  have hdiff : Measurable (Function.uncurry (fun x y =>
      -Q.P 0 t x y - zsc_spectral_kernel D rs t k x y)) := hm.neg.sub hj
  rw [zsc_lift_operator_norm (hf.schwartz.contDiff 0 h0).continuous.measurable
    (hf.nonnegative 0 h0) hdiff (hK.sub hJ) hr hUV]
  exact ENNReal.ofReal_le_ofReal hnorm

#print axioms zsc_lift_operator_norm
#print axioms zsc_reference_kernel_bound

end RieszChaos.ProofsB
