module

public import RieszChaos.ProofsB.S4.S4Scales
public import RieszChaos.ProofsB.S4.S4Defs

/-! # Persistence of the mark bound under a change in scaled coordinates -/
@[expose] public section
namespace RieszChaos.ProofsB

theorem sge_unscale_contraction {row : ScalesRow} (hr : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (z : Phase) :
    ‖unscalePhase (signBPrime row N) (signH row N) z‖ ≤ ‖z‖ := by
  have hh := signH_pos' row hN
  have hb := signBPrime_pos' row hN
  obtain ⟨h₁,h₂⟩ := signBPrime_le_signB_le_signH row hr hN
  have hbh := h₁.trans h₂
  have hble := hbh.trans (signH_le_one' row hr hN)
  have hdiv := (div_le_one hh).mpr hbh
  simp only [unscalePhase, Prod.norm_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos hb, abs_of_pos (div_pos hb hh)]
  exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) hble)
    (mul_le_of_le_one_left (norm_nonneg _) hdiv)

theorem sge_bracket_of_near {z w : Phase} {B : ℝ} (hB : 0 < B)
    (hz : japaneseBracket z < B / 2) (h : ‖w - z‖ ≤ 1/4) :
    japaneseBracket w < B := by
  have ha (x y : Pos) (hxy : ‖x - y‖ ≤ 1/4) :
      ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 1/8 := by
    have hle : ‖x‖ ≤ ‖y‖ + 1/4 := by linarith [norm_sub_norm_le x y]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [sq_nonneg (‖y‖ - 1/4)]
  have h1 := ha w.1 z.1 ((norm_fst_le (w - z)).trans h)
  have h2 := ha w.2 z.2 ((norm_snd_le (w - z)).trans h)
  unfold japaneseBracket phaseNormSq at hz ⊢
  have ht := (Real.sqrt_lt (by positivity) (by positivity)).mp hz
  apply (Real.sqrt_lt (by positivity) hB.le).mpr
  nlinarith [sq_nonneg B]

#print axioms sge_unscale_contraction
#print axioms sge_bracket_of_near
end RieszChaos.ProofsB
