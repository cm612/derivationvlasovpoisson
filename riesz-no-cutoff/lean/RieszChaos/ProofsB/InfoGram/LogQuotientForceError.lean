module

public import RieszChaos.ProofsB.InfoGram.FieldQuotientRemainder

/-! # The first log-quotient force can use the reference score only -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped RealInnerProductSpace

/-- No parameter derivative of the transporting velocity score is
required to estimate the error in a first directional quotient. -/
theorem infoGram_log_quotient_force_error {T t h M B e : ℝ} {f g : ℝ→Phase→ℝ}
    (hf : SoftProfileCoulomb T f) (hg : SoftProfileCoulomb T g)
    (ht : t∈softTimeInterval T) (hh : h≠0) (hM : 0 ≤ M) (hsmall : M*|h| ≤ 1)
    (hLog : ∀ z,|Real.log (g t z)-Real.log (f t z)| ≤ M*|h|)
    (z : Phase) (hB : ‖velocityScore f t z‖ ≤ B)
    (he : ‖velocityScore g t z-velocityScore f t z‖ ≤ e)
    (hfield : ‖h⁻¹ • (rieszField 2 g t z.1-rieszField 2 f t z.1)‖ ≤ M) :
    let d (q : Phase) := (Real.log (g t q)-Real.log (f t q))/h
    |inner ℝ (velocityScore g t z) (h⁻¹ • (rieszField 2 g t z.1-rieszField 2 f t z.1)) -
      inner ℝ (velocityScore f t z)
        (∫ q : Phase,(f t q*d q) • rieszKernel 2 (z.1-q.1))| ≤
      e*M+B*((M^2*|h|)*(∫ q : Phase,f t q*‖rieszKernel 2 (z.1-q.1)‖)) := by
  intro d
  let V := h⁻¹ • (rieszField 2 g t z.1-rieszField 2 f t z.1)
  let W := ∫ q : Phase,(f t q*d q) • rieszKernel 2 (z.1-q.1)
  let p := velocityScore g t z
  let q := velocityScore f t z
  have hW := infoGram_field_quotient_remainder hf hg ht hh hM hsmall hLog z.1
  change |inner ℝ p V-inner ℝ q W| ≤ _
  have hId : inner ℝ p V-inner ℝ q W =
      inner ℝ (p-q) V+inner ℝ q (V-W) := by
    rw [inner_sub_left,inner_sub_right]
    ring
  rw [hId]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul he hfield (norm_nonneg _) ((norm_nonneg _).trans he)))
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul hB hW (norm_nonneg _) ((norm_nonneg _).trans hB))))

end RieszChaos.ProofsB
