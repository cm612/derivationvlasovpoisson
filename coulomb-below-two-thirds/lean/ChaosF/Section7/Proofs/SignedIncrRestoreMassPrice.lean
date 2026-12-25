module

public import ChaosF.Section7.Proofs.SignedIncrRestoreFinalPrice
public import Mathlib.Data.ENNReal.Real

@[expose] public section
namespace ChaosF.S7
open scoped ENNReal

theorem signed_restore_mass_price (R w q C D B M W P₁ P₂ P₃ : ℝ)
    (hR : 0 < R) (hw : 0 < w) (hq : 0 ≤ q) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hW : 0 ≤ W) (h₁ : 0 ≤ P₁) (h₂ : 0 ≤ P₂) (h₃ : 0 ≤ P₃)
    (hB : 0 ≤ B) (hBD : B ≤ D) :
    (ENNReal.ofReal B*(ENNReal.ofReal (4/R))^3 *
      (ENNReal.ofReal (q*(3*C*w))*(2*(ENNReal.ofReal M*ENNReal.ofReal P₁+
        ENNReal.ofReal P₂+ENNReal.ofReal W*ENNReal.ofReal P₃)))) *
        ENNReal.ofReal (56*R/w) ≤
      ENNReal.ofReal ((21504*D*C)*(q/R^2)*(M*P₁+P₂+W*P₃)) := by
  let P := M*P₁+P₂+W*P₃
  have hP : 0 ≤ P := by unfold P; positivity
  have hE : ENNReal.ofReal M*ENNReal.ofReal P₁+ENNReal.ofReal P₂+
      ENNReal.ofReal W*ENNReal.ofReal P₃ = ENNReal.ofReal P := by
    unfold P
    rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hM h₁) h₂) (mul_nonneg hW h₃),
      ENNReal.ofReal_add (mul_nonneg hM h₁) h₂,ENNReal.ofReal_mul hM,ENNReal.ofReal_mul hW]
  rw [hE,←ENNReal.ofReal_pow (by positivity : 0 ≤ 4/R)]
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    ←ENNReal.ofReal_mul (by positivity : 0 ≤ q*(3*C*w)),
    ←ENNReal.ofReal_mul hB,←ENNReal.ofReal_mul (by positivity : 0 ≤ B*(4/R)^3),
    ←ENNReal.ofReal_mul (by positivity : 0 ≤ B*(4/R)^3*(q*(3*C*w)*(2*P)))]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (21504*B*C)*(q/R^2)*P := by field_simp [hR.ne',hw.ne']; ring
    _ ≤ (21504*D*C)*(q/R^2)*P := by gcongr

end ChaosF.S7
