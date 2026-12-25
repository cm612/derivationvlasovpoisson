module

public import ChaosF.Section7.Proofs.OutOMatFinish
public import ChaosF.Section7.Proofs.OutOMatInputTest

/-! # The exterior tests on the original product law -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7

theorem out_o_mat_test (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a (out_o_Matrix κ) :=
  out_o_mat_finish P Bs T pad Cf cf κ a (out_o_mat_inputs_test P hP Bs T pad Cf cf κ a hκ ha)

theorem out_o_tests (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    OnArray P Bs T pad Cf cf a fun F L b Z Λ _ c S₀ S => L.Outer → RList F L b Z Λ S₀ →
      OutTests F L χ b Z (ypos F L b Z) κ Λ c S₀ S :=
  out_o_assemble P hP Bs T pad Cf cf κ a χ hχ hκ ha
    (out_o_mat_test P hP Bs T pad Cf cf κ (a+1) hκ (by linarith))

end ChaosF.Proofs
