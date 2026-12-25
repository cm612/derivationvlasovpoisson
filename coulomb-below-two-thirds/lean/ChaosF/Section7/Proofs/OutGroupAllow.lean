module

public import ChaosF.Section7.Proofs.OutAllowanceSum
public import ChaosF.Section7.Proofs.OutGroupCost

/-! # The allowance and logarithmic factor in the long-step cover -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S7

lemma out_group_allow {N : ℕ} (hN : 2 ≤ N) (R : Run N) (E : Env)
    (Z : ℝ → Config N) (te : ℝ) (J : Finset (Fin N)) (jo : ℕ) (I : Step N)
    (hI : IsLong R E Z te J jo I) : likelihoodScale N ≤ I.P := by
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hinner (i : ℕ) : 0 ≤ (R.inner E Z te i).P :=
    add_nonneg hp (Nat.cast_nonneg _)
  have hH : 0 < scH N := powScale_pos _ (by omega)
  obtain ⟨_,hm,ho⟩ := out_allowance_scales hN
  cases hI with
  | outer _ =>
    exact le_add_of_le_of_nonneg
      (le_mul_of_one_le_right hp ((one_le_div hH).mpr (hm.trans ho)))
      (Finset.sum_nonneg (fun i _ => hinner i))
  | aux k _ _ =>
    exact le_add_of_le_of_nonneg
      (le_mul_of_one_le_right hp ((one_le_div hH).mpr hm))
      (Finset.sum_nonneg (fun i _ => hinner i))

lemma out_group_multiplier {N : ℕ} (hN : 2 ≤ N) (n m : ℕ) {d h C V Cf : ℝ}
    (hd : 0 < d) (hh : d ≤ h) (hc : 0 < C) (hf : 0 < Cf) (hv : 0 ≤ V)
    (hV : 1+V ≤ (6+2*Cf)*logScale N^2) :
    C * Real.log ((N:ℝ)^6)^m * (1+C*d/h) * ((n:ℝ)*(1+V)) ≤
      (C * 6^m * (1+C) * ((n:ℝ)*(6+2*Cf))) * logScale N^(m+2) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' := zero_lt_one.trans_le hn
  have hL := pe_one_le_L hN
  have hh' := hd.trans_le hh
  have hlog : Real.log ((N:ℝ)^6) ≤ 6 * logScale N := by
    rw [Real.log_pow]
    push_cast
    unfold logScale RepulsiveChaos.logScale
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hn' (by linarith)) (by norm_num)
  have hlog0 : 0 ≤ Real.log ((N:ℝ)^6) := Real.log_nonneg (one_le_pow₀ hn)
  have hratio : 1+C*d/h ≤ 1+C := by
    rw [mul_div_assoc]
    exact add_le_add_right (mul_le_of_le_one_right hc.le ((div_le_one hh').mpr hh)) _
  calc
    _ ≤ C * (6 * logScale N)^m * (1+C) * ((n:ℝ)*((6+2*Cf)*logScale N^2)) := by
      apply mul_le_mul _ (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg n)) (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog _) hc.le)
        hratio (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, pow_add]; ring

end ChaosF.Proofs
