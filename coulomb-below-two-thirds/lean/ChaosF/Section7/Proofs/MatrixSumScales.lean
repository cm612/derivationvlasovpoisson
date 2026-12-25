module
public import ChaosF.Section7.Proofs.PthPropTime

@[expose] public section
namespace ChaosF.Proofs
open S6 S7

/-- At the worst allowed cutoff exponent 0.739, dense/light matrix
terms have a strict power margin. The actual step size appears on both
sides, including the shorter inner level. -/
theorem matrix_sum_dense_scalar {N : ℕ} (hN : 2≤N) (L : Restart N)
    (hlevel : L.Outer∨L.InnerL) (β : ℝ) (hβ : BetaRange β) :
    L.I.h^2*scTau N^2*Real.sqrt (scTau N/coreRadius β N^2)*Real.sqrt L.I.h
      ≤ tiny L (1/50)/scTau N := by
  obtain ⟨ht,hth,_,_,hh,hd⟩ := pth_prop_time hN L hlevel
  have hn₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn : 0<(N:ℝ) := zero_lt_one.trans_le hn₁
  have hp : 0<L.I.h := ht.trans_le hth
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hε : 0<coreRadius β N := Real.rpow_pos_of_pos hn _
  have heps : (N:ℝ)^(-(739/1000:ℝ))≤coreRadius β N := by
    unfold coreRadius
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg hβ.2)
  have hpow : L.I.h^3*scTau N^7 ≤ coreRadius β N^2*((N:ℝ)^(-(1/50:ℝ))*likelihoodScale N)^2 := by
    calc
      _ ≤ sch1 N^3*scTau N^7 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hh _) (by positivity)
      _ ≤ ((N:ℝ)^(-(739/1000:ℝ)))^2*((N:ℝ)^(-(1/50:ℝ))*likelihoodScale N)^2 := by
        unfold sch1 scTau powScale likelihoodScale
        simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
        apply Real.rpow_le_rpow_of_exponent_le hn₁
        norm_num [eta]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) heps _) (sq_nonneg _)
  have hsq : (L.I.h^2*scTau N^2*Real.sqrt (scTau N/coreRadius β N^2)*Real.sqrt L.I.h)^2
      ≤ (tiny L (1/50)/scTau N)^2 := by
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (div_nonneg hτ.le (sq_nonneg _))]
    unfold tiny
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos hτ 2)).2
    have H := mul_le_mul_of_nonneg_right hpow (show 0≤L.I.h^2/coreRadius β N^2 by positivity)
    -- Both sides are polynomial after clearing the positive cutoff denominator.
    field_simp [hε.ne'] at H ⊢
    convert H using 1 <;> ring
  exact le_of_sq_le_sq hsq (div_nonneg (mul_nonneg (Real.rpow_nonneg hn.le _) (mul_nonneg (Real.rpow_nonneg hn.le _) hp.le)) hτ.le)

end ChaosF.Proofs
