module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.MeetProb

/-! # Part F, Section 9: probability of a prescribed centre -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set
open scoped ENNReal

theorem lngA_centre_mass {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {H W : ℝ} (hh : 0 < H) (hw : 0 ≤ W) (c : Phase) :
    RepulsiveChaos.markLaw f t₀ {z | ‖Sparse.mark H 0 0 z - c‖ ≤ W} ≤
      ENNReal.ofReal (Cf * sp_C0^2 * H^3 * W^6) := by
  have htpad : t₀ ∈ paddedWindow T pad := by
    exact ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have htbox : t₀ + (0 : ℝ) ∈ Icc (-pad / 2) (T + pad / 2) :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have href (z : Phase) : ref φ t₀ 0 z = z := by
    unfold ref
    rw [add_zero]
    exact hφ.self t₀ htpad z
  have hbox := sp_box T pad Cf cf f hf φ hφ hf.pad_pos hf.T_pos t₀ ht 0 htbox (H • c.1, c.2) (H*W) W (by positivity) hw
  simp only [href] at hbox
  refine (measure_mono ?_).trans (hbox.trans_eq ?_)
  · intro z hz
    have hx := (norm_fst_le _).trans hz
    have hv := (norm_snd_le _).trans hz
    refine ⟨?_,hv⟩
    simp only [Prod.fst_sub,Sparse.mark,sub_self,zero_smul,sub_zero] at hx
    have h := mul_le_mul_of_nonneg_left hx hh.le
    have hm : ‖H • (H⁻¹ • z.1 - c.1)‖ ≤ H * W := by
      rw [norm_smul,Real.norm_of_nonneg hh.le]
      exact h
    rw [smul_sub,smul_inv_smul₀ hh.ne'] at hm
    exact hm
  · congr 1
    ring

end ChaosF.Proofs
