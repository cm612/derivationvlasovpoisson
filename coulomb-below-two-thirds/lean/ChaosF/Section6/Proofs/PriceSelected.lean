module

public import ChaosF.Section6.PredDefs
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace ChaosF.S6

open MeasureTheory Set

theorem matching_Bw_nonneg {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N)
    (J : Set ℝ) (i k : Fin N) : 0 ≤ F.Bw s Z J i k := by
  unfold Pred.Bw
  apply mul_nonneg
  · simp only [charge,scTau,powScale]
    positivity
  · apply integral_nonneg
    intro t
    simp only [scRf,powScale]
    positivity

/-- The selected row condition lets the untruncated restoration price use
the capped coarse sum without losing a power of N. -/
theorem price_selected_cap {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N) (i j k : Fin N)
    (hN : 1 ≤ N) (hSel : F.Selected s Z i j) (hki : k ≠ i) (hkj : k ≠ j) :
    F.Bw s Z (Icc F.α F.θ) i k ≤ 1 ∧ F.Bw s Z (Icc F.α F.θ) j k ≤ 1 := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : (0:ℝ) < N := by linarith
  have hgz : (1:ℝ) ≤ gz 16 N := by
    unfold gz
    simpa using Real.rpow_le_rpow_of_exponent_le hx (show (0:ℝ) ≤ 16*(eta/50) by norm_num [eta])
  have h (a : Fin N) (h' : F.crow s Z a k < 1) :
      F.Bw s Z (Icc F.α F.θ) a k ≤ 1 := by
    let b := F.Bw s Z (Icc F.α F.θ) a k
    let c := F.Cw s Z (Icc F.α F.θ) a k
    have h'': gz 16 N * (b^4+c^4/scRf N^4) < 1 := by
      by_contra! hd
      change min 1 (gz 16 N*(b^4+c^4/scRf N^4)) < 1 at h'
      rw [min_eq_left hd] at h'
      exact lt_irrefl _ h'
    have hB0 : 0 ≤ b := matching_Bw_nonneg _ _ _ _ _ _
    have hc0 : 0 ≤ c^4/scRf N^4 := by simp only [scRf,powScale]; positivity
    have hpow : b^4 < 1 := calc
      _ ≤ 1*(b^4+c^4/scRf N^4) := by linarith
      _ ≤ gz 16 N*(b^4+c^4/scRf N^4) := mul_le_mul_of_nonneg_right hgz (by positivity)
      _ < _ := h''
    have h' : b^4 ≤ (1:ℝ)^4 := by simpa using hpow.le
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) zero_le_one h'
  exact ⟨h i (hSel k hki hkj).1,h j (hSel k hki hkj).2⟩

theorem price_Jw_comm {N : ℕ} (F : Pred) (s A : ℝ) (Z : Config N)
    (J : Set ℝ) (i j : Fin N) : F.Jw s Z A J i j = F.Jw s Z A J j i := by
  have h (u : ℝ) : F.rel s Z j i u = -F.rel s Z i j u := by
    unfold Pred.rel
    abel
  simp only [Pred.Jw,h,Prod.fst_neg,Prod.snd_neg,norm_neg]

end ChaosF.S6
