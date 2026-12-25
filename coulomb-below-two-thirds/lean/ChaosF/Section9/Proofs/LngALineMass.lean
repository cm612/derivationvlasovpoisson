module

public import ChaosF.Section9.Proofs.LngCLaunchLineScale
public import ChaosF.Section9.Proofs.LngALineRound

/-! # Expected number in a single rounded line test -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set
open scoped ENNReal

lemma lngA_line_mass {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T) (z c : Phase) (H r V : ℝ)
    (hH : 0 ≤ H) (hr : 0 < r) (hV : 0 ≤ V) (hR : r ≤ H*V) :
    (RepulsiveChaos.markLaw f t₀ (lngA_line z c H r V)).toReal ≤
      (1000 * Cf * sp_C0^2 + 1) * V^3 * (H*V) * r^2 := by
  have hW : t₀ ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1,hf.pad_pos],by linarith [ht.2,hf.pad_pos]⟩
  have hi := sp_init_le (f t₀) Cf (sp_density_le T pad Cf cf f hf t₀ hW) (lngA_line z c H r V)
  have h := hi.trans (mul_le_mul_of_nonneg_left (lngA_line_vol z c H r V hH hr hV hR) zero_le)
  have hc := hf.C_pos
  have hsp := sp_C0_nonneg
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at h'
  refine h'.trans ?_
  linarith only [show 0 ≤ V^3 * (H*V) * r^2 by positivity]

end ChaosF.Proofs
