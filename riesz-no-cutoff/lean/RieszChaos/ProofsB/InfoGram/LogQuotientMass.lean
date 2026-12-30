module

public import RieszChaos.ProofsB.InfoGram.LogQuotientRemainder

/-! # The finite-h log quotient is centered up to a vanishing error -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory

/-- Finite increments do not have exactly zero log-score mean; equal
mass combined with the scalar relative remainder gives the correct
first-order bound. -/
theorem infoGram_log_quotient_mass {T t h M : ℝ} {f g : ℝ→Phase→ℝ}
    (hf : SoftProfileCoulomb T f) (hg : SoftProfileCoulomb T g)
    (ht : t∈softTimeInterval T) (hh : h≠0) (hM : 0 ≤ M) (hsmall : M*|h| ≤ 1)
    (hLog : ∀ z,|Real.log (g t z)-Real.log (f t z)| ≤ M*|h|)
    (hMass : (∫ z,f t z)=1) (hMass' : (∫ z,g t z)=1) :
    let d (z : Phase) := (Real.log (g t z)-Real.log (f t z))/h
    |∫ z,f t z*d z| ≤ M^2*|h| := by
  intro d
  have hfi : Integrable (f t) := hf.classical.integrable t ht
  have hgi : Integrable (g t) := hg.classical.integrable t ht
  have hdm : Measurable d := by
    unfold d
    exact ((hg.regularity.slice_contDiff t ht).continuous.measurable.log.sub
      (hf.regularity.slice_contDiff t ht).continuous.measurable.log).div_const _
  have hd (z : Phase) : |d z| ≤ M := by
    change |(Real.log (g t z)-Real.log (f t z))/h| ≤ M
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hh)).mpr (hLog z)
  have hdi : Integrable (fun z=>f t z*d z) := by
    have H := hfi.bdd_smul M hdm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z=>by simpa only [Real.norm_eq_abs] using hd z)
    exact H.congr (Filter.Eventually.of_forall fun z=>by change d z*f t z=f t z*d z; ring)
  have hQ : Integrable (fun z=>(g t z-f t z)/h) := (hgi.sub hfi).div_const _
  have hq : (∫ z,(g t z-f t z)/h)=0 := by
    rw [integral_div,integral_sub hgi hfi,hMass,hMass',sub_self,zero_div]
  calc
    _ = |∫ z,(g t z-f t z)/h-f t z*d z| := by
      rw [integral_sub hQ hdi,hq,zero_sub,abs_neg]
    _ ≤ ∫ z,|(g t z-f t z)/h-f t z*d z| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun z : Phase=>(g t z-f t z)/h-f t z*d z)
    _ ≤ ∫ z,f t z*(M^2*|h|) := by
      refine integral_mono ?_ (hfi.mul_const _) ?_
      · simpa only [Real.norm_eq_abs,Pi.sub_apply] using (hQ.sub hdi).norm
      · intro z
        have H := infoGram_log_quotient_remainder (SoftProfileCoulomb.positive_at hf ht z)
          (SoftProfileCoulomb.positive_at hg ht z) hh hM (hLog z) hsmall
        simpa only [d,mul_assoc] using H
    _ = _ := by rw [integral_mul_const,hMass,one_mul]

end RieszChaos.ProofsB
