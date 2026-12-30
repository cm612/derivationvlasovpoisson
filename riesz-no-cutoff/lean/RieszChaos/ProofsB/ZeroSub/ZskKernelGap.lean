module

public import RieszChaos.ProofsB.ZeroSub.ZskKernelNorm

/-! # Converting differences between common-space operators and kernels -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

theorem zsk_sub_represents {K L : Phase → Phase → ℝ}
    {A B : Lp ℝ 2 (volume : Measure Phase) →L[ℝ] Lp ℝ 2 (volume : Measure Phase)}
    (hK : IsHilbertSchmidtKernel volume K) (hL : IsHilbertSchmidtKernel volume L)
    (hA : RepresentsIntegralOperator K A) (hB : RepresentsIntegralOperator L B) :
    RepresentsIntegralOperator (K - L) (A - B) := by
  intro v
  filter_upwards [Lp.coeFn_sub (A v) (B v), hA v, hB v, krn_section_integrable hK v,
    krn_section_integrable hL v] with z hz ha hb hk hl
  change ((A v - B v : Lp ℝ 2 (volume : Measure Phase)) : Phase → ℝ) z =
    ∫ y, (K z y - L z y) * v y
  rw [hz]
  change (A v : Phase → ℝ) z - (B v : Phase → ℝ) z = _
  rw [ha, hb]
  simp_rw [sub_mul]
  exact (integral_sub hk hl).symm

/-- The common-space Lebesgue second norm bounds the Hilbert–Schmidt norm
of the difference of any two represented operators. -/
theorem zsk_operator_gap_of_kernel_gap {g f : ℝ → Phase → ℝ} {s t : ℝ}
    {K L : Phase → Phase → ℝ}
    {A : Lp ℝ 2 (vlasovMeasure g s) →L[ℝ] Lp ℝ 2 (vlasovMeasure g s)}
    {B : Lp ℝ 2 (vlasovMeasure f t) →L[ℝ] Lp ℝ 2 (vlasovMeasure f t)}
    (hg : Measurable (g s)) (hgn : ∀ z, 0 ≤ g s z)
    (hf : Measurable (f t)) (hfn : ∀ z, 0 ≤ f t z)
    (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
    (hKhs : IsHilbertSchmidtKernel (vlasovMeasure g s) K)
    (hLhs : IsHilbertSchmidtKernel (vlasovMeasure f t) L)
    (hA : RepresentsIntegralOperator K A) (hB : RepresentsIntegralOperator L B) :
    ∃ h : IsHilbertSchmidt (zskExtendOperator hg hgn A - zskExtendOperator hf hfn B),
      eLpNorm (zsbLift (g s) K - zsbLift (f t) L) 2 volume = ENNReal.ofReal (hsNorm _ h) := by
  let K' z w := zsbLift (g s) K (z,w)
  let L' z w := zsbLift (f t) L (z,w)
  have hlift {u : Phase → ℝ} {J : Phase → Phase → ℝ}
      (hu : Measurable u) (hJ : Measurable (Function.uncurry J)) :
      Measurable (zsbLift u J) := by
    unfold zsbLift
    exact (Real.continuous_sqrt.measurable.comp
      ((hu.comp measurable_fst).mul (hu.comp measurable_snd))).mul hJ
  have hmem {u : ℝ → Phase → ℝ} {r : ℝ} {J : Phase → Phase → ℝ}
      (hu : Measurable (u r)) (hun : ∀ z, 0 ≤ u r z)
      (hJ : Measurable (Function.uncurry J)) (hJhs : IsHilbertSchmidtKernel (vlasovMeasure u r) J) :
      IsHilbertSchmidtKernel volume (fun z w => zsbLift (u r) J (z,w)) := by
    change MemLp (zsbLift (u r) J) 2 ((volume : Measure Phase).prod volume)
    rw [← Measure.volume_eq_prod,
      memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (hlift hu hJ).aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat] using
      (zsk_hilbertSchmidtKernel_iff hu hun hJ).mp hJhs
  have ha : IsHilbertSchmidtKernel volume K' := hmem hg hgn hK hKhs
  have hb : IsHilbertSchmidtKernel volume L' := hmem hf hfn hL hLhs
  have hr := zsk_sub_represents ha hb (zsk_extend_represents hg hgn hA)
    (zsk_extend_represents hf hfn hB)
  have hdiff : IsHilbertSchmidtKernel volume (K' - L') := ha.sub hb
  have h := isHilbertSchmidt_of_representsIntegralOperator_proof hdiff hr
  refine ⟨h, zsk_kernel_eLpNorm_eq ?_ hr h⟩
  rw [Measure.volume_eq_prod]
  exact hdiff

#print axioms zsk_sub_represents
#print axioms zsk_operator_gap_of_kernel_gap

end RieszChaos.ProofsB
