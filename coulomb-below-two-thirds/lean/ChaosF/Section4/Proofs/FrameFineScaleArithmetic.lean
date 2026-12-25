module
public import ChaosF.Setting.Scales
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace ChaosF.Proofs
open Filter
theorem frame_fine_scale_arithmetic (β : ℝ) (hβ : β≤739/1000)
    (N : ℕ) (hN : 2≤N) :
    (charge N/coreRadius β N)/scH N≤powScale (-60) N ∧
    (charge N/coreRadius β N)/(scD N*powScale (-108590) N^(-(2/3:ℝ)))≤powScale (-60) N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  unfold charge coreRadius
  rw [←Real.rpow_neg_one (N:ℝ),←Real.rpow_sub hn]
  constructor
  · unfold scH powScale
    rw [←Real.rpow_sub hn]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    norm_num [eta]
    linarith
  · unfold scD powScale
    rw [←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    norm_num [eta]
    linarith
end ChaosF.Proofs
