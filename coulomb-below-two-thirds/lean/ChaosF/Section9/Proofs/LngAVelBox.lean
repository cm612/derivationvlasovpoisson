module

public import ChaosF.Section3.Proofs.VisitOne

/-! # Part F, Section 9: a position box with a launch-velocity restriction -/

@[expose] public section

namespace ChaosF.Proofs

open S3 MeasureTheory Set
open scoped ENNReal

lemma lngA_vel_box (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (s : ℝ) (hs : 0 ≤ s) (hpad : s < pad) (hsm : max 1 Cf * s ≤ 1 / 21)
    (c v : Pos) (r V : ℝ) (hr : 0 ≤ r) (hV : 0 ≤ V) :
    RepulsiveChaos.markLaw f t₀ {z | ‖(ref φ t₀ s z).1 - c‖ ≤ r ∧ ‖z.2 - v‖ ≤ V} ≤
      ENNReal.ofReal (Cf * (sp_C0 * (4 * r) ^ 3) * (sp_C0 * V ^ 3)) := by
  have hW (w : ℝ) (hw : w ∈ Icc t₀ (t₀ + s)) : w ∈ paddedWindow T pad :=
    ⟨by linarith [hw.1, ht₀.1, hf.pad_pos], by linarith [hw.2, ht₀.2]⟩
  have hle : t₀ ≤ t₀ + s := by linarith
  have he := hW t₀ ⟨le_rfl, hle⟩
  have hl := hW (t₀ + s) ⟨hle, le_rfl⟩
  have hstep : max 1 Cf * (t₀ + s - t₀) ≤ 1 / 21 := by
    rwa [add_sub_cancel_left]
  let A : Set Phase := {z | ‖(ref φ t₀ s z).1 - c‖ ≤ r ∧ ‖z.2 - v‖ ≤ V}
  have hvol : volume A ≤
      ENNReal.ofReal (sp_C0 * V ^ 3) * ENNReal.ofReal (sp_C0 * (4 * r) ^ 3) := by
    simpa only [A, ref, and_comm] using
      vp_fiber_vp T pad Cf cf f hf φ hφ t₀ (t₀ + s) he hl hle hW hstep v c V r hV hr
  have hC : 0 ≤ Cf * (sp_C0 * (4 * r) ^ 3) :=
    mul_nonneg hf.C_pos.le (mul_nonneg sp_C0_nonneg (pow_nonneg (by positivity) _))
  calc
    RepulsiveChaos.markLaw f t₀ A ≤ ENNReal.ofReal Cf * volume A :=
      sp_init_le (f t₀) Cf (sp_density_le T pad Cf cf f hf t₀ he) A
    _ ≤ ENNReal.ofReal Cf * (ENNReal.ofReal (sp_C0 * V ^ 3) * ENNReal.ofReal (sp_C0 * (4 * r) ^ 3)) :=
      mul_le_mul_of_nonneg_left hvol zero_le
    _ = _ := by
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hf.C_pos.le]
      ac_rfl

end ChaosF.Proofs
