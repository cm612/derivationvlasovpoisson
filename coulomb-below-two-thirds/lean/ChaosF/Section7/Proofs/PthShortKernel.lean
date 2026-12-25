module

public import ChaosF.Section6.PredDefs
public import ChaosF.Section2.Proofs.ExtKernel
public import ChaosF.Section4.Proofs.MissSecant

/-! # The common Coulomb kernel and its secant bound on short visits -/

@[expose] public section

namespace ChaosF.Proofs

open S6

theorem pth_short_kernel {N : ℕ} (F : Pred) (Bs : ℕ → ℝ) (χ : ℝ → ℝ)
    (hχ : RadialCutoff χ) (hζ : Cutoff F.E.ζ) (hK : IsTrunc Bs (scRf N) F.KR)
    (d h : ℝ) (hε : 0 < F.E.ε N) (hed : F.E.ε N ≤ d / 4)
    (hd : 0 < d) (hdh : d ≤ h) (hr : scRf N ≤ h) (x : Pos) (hx : h ≤ ‖x‖) :
    F.E.K N x = (‖x‖ ^ 3)⁻¹ • x ∧ F.KR x = F.E.K N x ∧
      outForce χ F.E.ζ (F.E.ε N) d x = F.E.K N x := by
  have hc : F.E.K N x = (‖x‖ ^ 3)⁻¹ • x := xt_coreForce_far hζ hε (by linarith)
  have hratio : 2 ≤ ‖x‖ / (d / 4) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨hc, ?_, ?_⟩
  · rw [hK.outside x (hr.trans hx), hc]
    simp only [CoulombCutoff.coulombKernel, one_mul]
  · rw [xt_out_factor, hχ.outer _ hratio, sub_zero, one_smul]
    rfl

private lemma pth_short_inv_cube {h r s : ℝ} (hh : 0 < h) (hr : h ≤ r) (hs : s ≤ 2 * r) :
    (r ^ 3)⁻¹ ≤ 8 * ((max h s) ^ 3)⁻¹ := by
  have hpos : 0 < max h s := hh.trans_le (le_max_left _ _)
  have hmax : max h s ≤ 2 * r := max_le (by linarith) hs
  calc
    _ = 8 * (((2 : ℝ) * r) ^ 3)⁻¹ := by rw [mul_pow, mul_inv_rev]; norm_num; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (inv_anti₀ (pow_pos hpos 3) (pow_le_pow_left₀ hpos.le hmax 3)) (by norm_num)

theorem pth_short_secant (a b x y X : Pos) {h : ℝ} (hh : 0 < h) (hab : ‖a - b‖ ≤ h)
    (ha : h ≤ ‖a - x‖) (hb : h ≤ ‖b - y‖)
    (hX : ‖X - x‖ ≤ 2 * ‖a - x‖) (hY : ‖X - y‖ ≤ 2 * ‖b - y‖) :
    ‖(‖a - x‖ ^ 3)⁻¹ • (a - x) - (‖b - y‖ ^ 3)⁻¹ • (b - y)‖ ≤
      32 * (h + ‖x - y‖) * (((max h ‖X - x‖) ^ 3)⁻¹ + ((max h ‖X - y‖) ^ 3)⁻¹) := by
  have hdist : ‖(a - x) - (b - y)‖ ≤ h + ‖x - y‖ := by
    rw [show (a - x) - (b - y) = (a - b) - (x - y) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hQ (u : Pos) : 0 ≤ ((max h ‖X - u‖) ^ 3)⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (hh.le.trans (le_max_left _ _)) _)
  calc
    _ ≤ 4 * ((‖a - x‖ ^ 3)⁻¹ + (‖b - y‖ ^ 3)⁻¹) * ‖(a - x) - (b - y)‖ :=
      miss_coulomb_secant _ _ (hh.trans_le ha) (hh.trans_le hb)
    _ ≤ 4 * (8 * ((max h ‖X - x‖) ^ 3)⁻¹ + 8 * ((max h ‖X - y‖) ^ 3)⁻¹) *
        (h + ‖x - y‖) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (add_le_add (pth_short_inv_cube hh ha hX) (pth_short_inv_cube hh hb hY)) (by norm_num))
        hdist (norm_nonneg _) (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
