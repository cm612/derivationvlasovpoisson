module

public import RieszChaos.ProofsB.InfoGram.OscillatoryScore

/-! # A fixed width of each period lies in either velocity slice -/

@[expose] public section
namespace RieszChaos
open Set

noncomputable def infoGram_cosOffset (neg : Bool) : ℝ := if neg then Real.pi else 0

/-- Each positive or negative cosine slice contains a subinterval of width
π/6 in every period, including at the specified threshold. -/
theorem infoGram_cosine_period (neg : Bool) (k : ℤ) (s : ℝ)
    (hs : s ∈ Icc 0 (Real.pi/6)) :
    3/4 ≤ (if neg then -1 else 1 : ℝ) *
      Real.cos (s+infoGram_cosOffset neg+(k:ℝ)*(2*Real.pi)) := by
  rw [Real.cos_add_int_mul_two_pi]
  have hcos : Real.cos (Real.pi/6) ≤ Real.cos s :=
    Real.cos_le_cos_of_nonneg_of_le_pi hs.1 (by linarith [Real.pi_pos]) hs.2
  have hpos : 0 ≤ Real.cos (Real.pi/6) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
  have h3 : 3/4 ≤ Real.cos (Real.pi/6) := by
    by_contra! h
    have hh := mul_lt_mul_of_nonneg_of_pos h h.le hpos (by norm_num : (0:ℝ) < 3/4)
    rw [← pow_two, ← pow_two, Real.sq_cos_pi_div_six] at hh
    norm_num at hh
  cases neg
  · simpa [infoGram_cosOffset] using h3.trans hcos
  · simpa [infoGram_cosOffset,Real.cos_add_pi] using h3.trans hcos

end RieszChaos
