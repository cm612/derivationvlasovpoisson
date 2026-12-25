module

public import ChaosF.Section7.RestartDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace ChaosF.Proofs
open Set ChaosF.S7
set_option backward.isDefEq.respectTransparency false

private theorem pth_shell_cutoff_le {E : Env} {N : ℕ} (hN : 2 ≤ N) (hβ : BetaRange E.β) :
    E.ε N ≤ scRho N := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  unfold Env.ε coreRadius scRho powScale
  apply Real.rpow_le_rpow_of_exponent_le hn
  norm_num [eta]
  linarith [hβ.1]

/-- Every shell used in the work sum lies between the core and smoothing radii. -/
theorem pth_work_shell_range {N : ℕ} (F : S6.Pred) (hN : 2 ≤ N) (hβ : BetaRange F.E.β) :
    ∀ z ∈ shells F.E N, z ∈ Icc (F.E.ε N) (scRho N) := by
  intro z hz
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hρ : 0 < scRho N := Real.rpow_pos_of_pos hn _
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
  have hm : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  exact ⟨le_max_left _ _, max_le (pth_shell_cutoff_le hN hβ) (div_le_self hρ.le hm)⟩

private theorem pth_shell_down (ε ρ x : ℝ) (hε : 0 < ε) (hεx : ε ≤ x) (hxρ : x ≤ ρ) :
    ∃ m ≤ ⌈Real.logb 2 (ρ / ε)⌉₊, ρ / (2 : ℝ) ^ m ≤ x ∧ x ≤ 2 * (ρ / (2 : ℝ) ^ m) := by
  have hx : 0 < x := hε.trans_le hεx
  have hρ : 0 < ρ := hx.trans_le hxρ
  have hp := div_pos hρ hx
  let l := Real.logb 2 (ρ / x)
  let m := ⌈l⌉₊
  have hl : 0 ≤ l := Real.logb_nonneg (by norm_num) ((one_le_div hx).mpr hxρ)
  have hm : m ≤ ⌈Real.logb 2 (ρ / ε)⌉₊ := Nat.ceil_mono
    (Real.logb_le_logb_of_le (by norm_num) hp (div_le_div_of_nonneg_left hρ.le hε hεx))
  have hlo : ρ / x ≤ (2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) hp).mp (Nat.le_ceil l)
  have hhi : (2 : ℝ) ^ m ≤ (ρ / x) * 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.ceil_lt_add_one hl).le
    rwa [Real.rpow_natCast, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      show (2 : ℝ)^l = ρ / x from Real.rpow_logb (by norm_num) (by norm_num) hp] at h
  refine ⟨m, hm, ?_, ?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using (div_le_iff₀ hx).mp hlo)
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ x * ((ρ / x) * 2) := mul_le_mul_of_nonneg_left hhi hx.le
      _ = _ := by field_simp [hx.ne']

/-- Select a shell comparable to the radius, using the innermost shell for core radii. -/
theorem pth_work_shell {N : ℕ} (F : S6.Pred) (hN : 2 ≤ N) (hβ : BetaRange F.E.β)
    (r : ℝ) (_hr : 0 ≤ r) (hr' : r ≤ 2 * scRho N) :
    ∃ z ∈ shells F.E N, r ≤ 2 * z ∧ z ≤ 2 * max (F.E.ε N) r := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hερ := pth_shell_cutoff_le hN hβ
  by_cases hrρ : r ≤ scRho N
  · let x := max (F.E.ε N) r
    have hεx : F.E.ε N ≤ x := le_max_left _ _
    have hx : 0 < x := hε.trans_le hεx
    obtain ⟨m, hm, hlow, hhigh⟩ := pth_shell_down _ _ x hε hεx (max_le hερ hrρ)
    let z := max (F.E.ε N) (scRho N / (2 : ℝ) ^ m)
    refine ⟨z, Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩, ?_, ?_⟩
    · exact (le_max_right (F.E.ε N) r).trans (hhigh.trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
    · exact (max_le hεx hlow).trans (by linarith)
  · refine ⟨scRho N, ?_, hr', ?_⟩
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by simp [max_eq_right hερ]⟩
    · have h := (le_of_not_ge hrρ).trans (le_max_right (F.E.ε N) r)
      linarith [hε.trans_le hερ]

end ChaosF.Proofs
