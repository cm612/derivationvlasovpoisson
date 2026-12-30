module

public import RieszChaos.ProofsB.InfoGram.ShortPointwiseScoreEq

/-! # The density quotient and log quotient have a uniform relative error -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory

/-- The exact finite parameter differences of a positive density and
its logarithm differ only by a relative quadratic remainder. -/
theorem infoGram_log_quotient_remainder {f g h M : ℝ}
    (hf : 0<f) (hg : 0<g) (hh : h≠0) (hM : 0≤M)
    (hLog : |Real.log g-Real.log f|≤M*|h|) (hsmall : M*|h|≤1) :
    |(g-f)/h-f*((Real.log g-Real.log f)/h)|≤f*M^2*|h| := by
  let u := Real.log g-Real.log f
  have hu : |u|≤1 := hLog.trans hsmall
  have hExp : g=f*Real.exp u := by
    dsimp [u]
    rw [Real.exp_sub,Real.exp_log hg,Real.exp_log hf]
    field_simp
  have hA := Real.abs_exp_sub_one_sub_id_le hu
  have he : (g-f)/h-f*((Real.log g-Real.log f)/h)=f*(Real.exp u-1-u)/h := by
    rw [show Real.log g-Real.log f=u from rfl]
    conv_lhs => rw [hExp]
    ring
  rw [he,abs_div,abs_mul,abs_of_nonneg hf.le]
  have hH : 0 < |h| := abs_pos.mpr hh
  apply (div_le_iff₀ hH).mpr
  have hp : u^2≤(M*|h|)^2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) hLog 2
  exact (mul_le_mul_of_nonneg_left (hA.trans hp) hf.le).trans_eq (by ring)

end RieszChaos.ProofsB
