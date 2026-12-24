module

public import ChaosF.Setting.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace ChaosF.Proofs
open Filter Asymptotics
open scoped Topology

private theorem pth_power_small (a d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (N : ℝ) ^ (-a) ≤ d := by
  have ht := (tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact eventually_atTop.mp (ht.eventually (eventually_le_nhds hd))

/-- The launch-time stability factor on a forecast interval is eventually at most two. -/
theorem pth_exp_small (Cf : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Real.exp (max 1 Cf * scTau N) ≤ 2 := by
  have hC : 0 < max 1 Cf := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ := pth_power_small (100194 * eta) (Real.log 2 / max 1 Cf)
    (by norm_num [eta]) (div_pos (Real.log_pos (by norm_num)) hC)
  refine ⟨N₀, fun N hN => ?_⟩
  have hτ : scTau N ≤ Real.log 2 / max 1 Cf := by
    simpa [scTau, powScale, neg_mul] using hN₀ N hN
  have he : max 1 Cf * scTau N ≤ Real.log 2 := by
    simpa [mul_comm] using (le_div_iff₀ hC).mp hτ
  exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log (by norm_num))

private theorem pth_scale_compare (j : ℤ) (hj : -501919 < j) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 4 * scRf N ≤ 2 * powScale j N := by
  have hj' : (0 : ℝ) < (j : ℝ) + 501919 := by
    have hcast : (-501919 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    linarith
  obtain ⟨N₀, hN₀⟩ := pth_power_small (((j : ℝ) + 501919) * eta) (1 / 2)
    (mul_pos hj' (by norm_num [eta])) (by norm_num)
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp : 0 < powScale j N := Real.rpow_pos_of_pos hNp _
  have he : scRf N / powScale j N = (N : ℝ) ^ (-(((j : ℝ) + 501919) * eta)) := by
    unfold scRf powScale
    rw [← Real.rpow_sub hNp]
    congr 1
    push_cast
    ring
  have h := (div_le_iff₀ hp).mp (he.symm ▸ hN₀ N (by omega))
  linarith

/-- The smoothing radius is eventually smaller than each cutoff scale by a factor of two. -/
theorem pth_scale_small :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 4 * scRf N ≤ 2 * scYf N ∧
      4 * scRf N ≤ 2 * powScale (-281000) N ∧ 4 * scRf N ≤ 2 * powScale (-10000) N := by
  obtain ⟨Nf, hf⟩ := pth_scale_compare (-315000) (by norm_num)
  obtain ⟨Nv, hv⟩ := pth_scale_compare (-281000) (by norm_num)
  obtain ⟨Nu, hu⟩ := pth_scale_compare (-10000) (by norm_num)
  exact ⟨max Nf (max Nv Nu), fun N hN => ⟨hf N (by omega), hv N (by omega), hu N (by omega)⟩⟩

private theorem pth_log_small (D a : ℝ) (m : ℕ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, D * logScale N ^ m / (N : ℝ) ^ a ≤ 1 / 2 := by
  let A := (2 : ℝ) ^ a
  let ε := (1 / 2 : ℝ) / ((|D| + 1) * A)
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < |D| + 1 := by positivity
  have hε : 0 < ε := div_pos (by norm_num) (mul_pos hD hA)
  have ht : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have hb := ht.eventually ((isLittleO_log_rpow_rpow_atTop (m : ℝ) ha).bound hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hb
  refine ⟨max 1 N₀, fun N hN => ?_⟩
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp : (0 : ℝ) < N := by linarith
  have hg : 0 < (N : ℝ) ^ a := Real.rpow_pos_of_pos hNp _
  have hlog : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have h := hN₀ N (by omega)
  change ‖Real.log (2 * (N : ℝ)) ^ (m : ℝ)‖ ≤ ε * ‖(2 * (N : ℝ)) ^ a‖ at h
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.mul_rpow (by norm_num) hNp.le] at h
  change logScale N ^ m ≤ ε * (A * (N : ℝ) ^ a) at h
  have hD₀ : 0 ≤ |D| := abs_nonneg _
  have hc : (|D| + 1) * (ε * (A * (N : ℝ) ^ a)) = (1 / 2) * (N : ℝ) ^ a := by
    dsimp [ε]
    field_simp [hD.ne', hA.ne']
  apply (div_le_iff₀ hg).mpr
  calc
    _ ≤ (|D| + 1) * logScale N ^ m :=
      mul_le_mul_of_nonneg_right ((le_abs_self D).trans (by linarith)) (pow_nonneg hlog _)
    _ ≤ (|D| + 1) * (ε * (A * (N : ℝ) ^ a)) := mul_le_mul_of_nonneg_left h hD.le
    _ = _ := hc

/-- The polylogarithmic row bound makes the sum of the two guards at most the clipping threshold. -/
theorem pth_clip_small (C₁ : ℝ) (m₂ : ℕ) (Bs : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      let g := (N : ℝ) ^ (eta / 50)
      let Λ := C₁ * logScale N ^ m₂
      g * (2000 * Λ / g ^ 2 + 2 * ((g⁻¹) ^ 3 + max 0 (Bs 0) * (2000 * Λ / g ^ 2))) ≤ 1 := by
  let a := eta / 50
  let B := max 0 (Bs 0)
  have ha : 0 < a := by norm_num [a, eta]
  obtain ⟨N₁, hN₁⟩ := pth_log_small ((1 + 2 * B) * 2000 * C₁) a m₂ ha
  obtain ⟨N₂, hN₂⟩ := pth_power_small (2 * a) (1 / 4) (by positivity) (by norm_num)
  refine ⟨max 1 (max N₁ N₂), fun N hN => ?_⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let g := (N : ℝ) ^ a
  have hg : 0 < g := Real.rpow_pos_of_pos hNp _
  have hlog : (1 + 2 * B) * 2000 * (C₁ * logScale N ^ m₂) / g ≤ 1 / 2 := by
    simpa only [mul_assoc] using hN₁ N (by omega)
  have hinv : (g⁻¹) ^ 2 ≤ 1 / 4 := by
    have he : (g⁻¹) ^ 2 = (N : ℝ) ^ (-(2 * a)) := by
      unfold g
      rw [← Real.rpow_neg hNp.le, ← Real.rpow_mul_natCast hNp.le]
      congr 1
      push_cast
      ring
    rw [he]
    exact hN₂ N (by omega)
  change g * (2000 * (C₁ * logScale N ^ m₂) / g ^ 2 +
    2 * ((g⁻¹) ^ 3 + B * (2000 * (C₁ * logScale N ^ m₂) / g ^ 2))) ≤ 1
  calc
    _ = (1 + 2 * B) * 2000 * (C₁ * logScale N ^ m₂) / g + 2 * (g⁻¹) ^ 2 := by
      field_simp [hg.ne']
      ring
    _ ≤ 1 := by linarith

#print axioms pth_exp_small
#print axioms pth_scale_small
#print axioms pth_clip_small

end ChaosF.Proofs
