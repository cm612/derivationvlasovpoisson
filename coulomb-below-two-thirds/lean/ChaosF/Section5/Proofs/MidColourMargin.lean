module
public import ChaosF.Section5.Proofs.MidColourGood
public import ChaosF.Setting.Scales

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

theorem mid_colour_margin :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→
      7*(N:ℝ)*(2*Real.exp (2-200*logScale N))≤(N:ℝ)^(-100:ℤ) := by
  refine ⟨⌈14*Real.exp 2⌉₊,?_⟩
  intro N hNN hN
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hlog : Real.log N≤logScale N := by
    unfold logScale RepulsiveChaos.logScale
    exact Real.log_le_log hn (by linarith)
  have hpower : Real.exp (2-200*Real.log N)=Real.exp 2*(N:ℝ)^(-200:ℤ) := by
    rw [Real.exp_sub,show (200:ℝ)=(200:ℕ) by norm_num,Real.exp_natCast_mul]
    simp only [Real.exp_log hn]
    rw [zpow_neg,div_eq_mul_inv]; rfl
  have hExp : Real.exp (2-200*logScale N)≤Real.exp 2*(N:ℝ)^(-200:ℤ) :=
    (Real.exp_le_exp.mpr (by linarith)).trans_eq hpower
  have hNbig : 14*Real.exp 2≤(N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNN)
  have hNpow : (N:ℝ)^(99:ℕ)≥N := by
    simpa using (pow_le_pow_right₀ hn1 (show 1≤99 by norm_num))
  calc
    _ ≤ 7*(N:ℝ)*(2*(Real.exp 2*(N:ℝ)^(-200:ℤ))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by norm_num)) (by positivity)
    _ = 14*Real.exp 2*(N:ℝ)*(N:ℝ)^(-200:ℤ) := by ring
    _ ≤ (N:ℝ)^99*(N:ℝ)*(N:ℝ)^(-200:ℤ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hNbig.trans hNpow) hn.le) (by positivity)
    _ = _ := by
      calc
        _ = (N:ℝ)^(99:ℤ)*(N:ℝ)^(1:ℤ)*(N:ℝ)^(-200:ℤ) := by rw [zpow_one]; rfl
        _ = _ := by rw [←zpow_add₀ hn.ne',←zpow_add₀ hn.ne']; norm_num

end ChaosF.Proofs
