module
public import ChaosF.Section7.Proofs.PthPropTime
public import ChaosF.Section4.Proofs.SquareNearPrice
public import ChaosF.Section4.Proofs.MissPath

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

/-- The additive weighted-incidence term for the light entries has a
strict (thin) margin even at β=0.739. This calculation keeps the actual
step length rather than replacing it by its outer value on both sides. -/
theorem matrix_sum_light_scalar {N : ℕ} (hN : 2≤N) (L : Restart N)
    (hlevel : L.Outer∨L.InnerL) (β : ℝ) (hβ : BetaRange β) :
    L.I.h^2*likelihoodScale N*(charge N/coreRadius β N^2)*Real.sqrt (L.I.h/likelihoodScale N)
      ≤ tiny L (1/1000)/scTau N := by
  obtain ⟨ht,hth,_,_,hh,_⟩ := pth_prop_time hN L hlevel
  have hn₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn : 0<(N:ℝ) := zero_lt_one.trans_le hn₁
  have hH : 0<L.I.h := ht.trans_le hth
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hε : 0<coreRadius β N := Real.rpow_pos_of_pos hn _
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have heps : (N:ℝ)^(-(739/1000:ℝ))≤coreRadius β N := by
    unfold coreRadius
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg hβ.2)
  have hpow : L.I.h^3*charge N^2*scTau N^2≤
      ((N:ℝ)^(-(1/1000:ℝ)))^2*likelihoodScale N*coreRadius β N^4 := by
    calc
      _≤sch1 N^3*charge N^2*scTau N^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH.le hh _) (sq_nonneg _)) (sq_nonneg _)
      _≤((N:ℝ)^(-(1/1000:ℝ)))^2*likelihoodScale N*((N:ℝ)^(-(739/1000:ℝ)))^4 := by
        unfold sch1 scTau powScale charge likelihoodScale
        rw [←Real.rpow_neg_one]
        simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
        apply Real.rpow_le_rpow_of_exponent_le hn₁
        norm_num [eta]
      _≤_ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) heps _) (by positivity)
  have hsq : (L.I.h^2*likelihoodScale N*(charge N/coreRadius β N^2)*Real.sqrt (L.I.h/likelihoodScale N))^2
      ≤ (tiny L (1/1000)/scTau N)^2 := by
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (div_nonneg hH.le hp.le)]
    unfold tiny
    rw [div_pow,div_pow]
    apply (le_div_iff₀ (pow_pos hτ 2)).mpr
    have H := mul_le_mul_of_nonneg_right hpow (show 0≤L.I.h^2*likelihoodScale N/coreRadius β N^4 by positivity)
    field_simp [hε.ne',hp.ne'] at H ⊢
    convert H using 1 <;> ring
  exact le_of_sq_le_sq hsq (div_nonneg (mul_nonneg (Real.rpow_nonneg hn.le _) (mul_nonneg hp.le hH.le)) hτ.le)

/-- The distinct heavy tuple mean needs no cap loss; it is already
bounded by the leading (fixed-part) matrix budget. -/
theorem matrix_sum_distinct_scalar {N : ℕ} (hN : 2≤N) (L : Restart N)
    (hlevel : L.Outer∨L.InnerL) :
    L.I.h^2*(N*scTau N^3*L.I.h*dPlus L.I.h N)≤
      N*scTau N^3*(L.I.h^3*(charge N/L.I.d^3)*(L.I.h+a0 L.I.d N)) := by
  have hI : L.I.Scales := by
    rcases hlevel with h|h
    · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
    · exact Or.inl ⟨h.1,h.2.1⟩
  obtain ⟨hh,_,hd,_,hdD⟩ := miss_step_scales L.I hN hI
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hD : 0<scD N := Real.rpow_pos_of_pos hn _
  have hτ : 0≤scTau N := Real.rpow_nonneg hn.le _
  have hcap : 1≤charge N/L.I.d^3 := by
    apply (le_div_iff₀ (pow_pos hd 3)).mpr
    rw [one_mul]
    refine (pow_le_pow_left₀ hd.le hdD 3).trans_eq ?_
    unfold scD charge
    rw [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_neg_one]
    congr 1
    norm_num
  have hdp := square_dPlus_le_h L.I hN hI
  have ha : 0≤a0 L.I.d N := by unfold a0 scD likelihoodScale charge; positivity
  have H : dPlus L.I.h N≤(charge N/L.I.d^3)*(L.I.h+a0 L.I.d N) :=
    hdp.trans ((le_add_of_nonneg_right ha).trans (le_mul_of_one_le_left (by positivity) hcap))
  calc
    _ = (N*scTau N^3*L.I.h^3)*dPlus L.I.h N := by ring
    _ ≤ (N*scTau N^3*L.I.h^3)*((charge N/L.I.d^3)*(L.I.h+a0 L.I.d N)) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by ring

/-- Small direct partner: the boundary count at Rdir and the launch
speed lower bound Bf/8 make the direct price negligible, even with
the uncapped step-matrix maximum. -/
theorem matrix_sum_small_partner_scalar {N : ℕ} (hN : 2≤N) (L : Restart N)
    (hlevel : L.Outer∨L.InnerL) (β : ℝ) (hβ : BetaRange β) :
    L.I.h^2*(charge N/L.I.d^3)*((N:ℝ)*scRdir N*(charge N/(coreRadius β N*scBf N)))
      ≤ tiny L (1/5000)/scTau N := by
  obtain ⟨ht,hth,_,_,hh,hd⟩ := pth_prop_time hN L hlevel
  have hn₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn : 0<(N:ℝ) := zero_lt_one.trans_le hn₁
  have hH : 0<L.I.h := ht.trans_le hth
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hd₁ : 0<scd1 N := Real.rpow_pos_of_pos hn _
  have hd₀ : 0<L.I.d := hd₁.trans_le hd
  have hε : 0<coreRadius β N := Real.rpow_pos_of_pos hn _
  have hb : 0<scBf N := Real.rpow_pos_of_pos hn _
  have hq : 0≤charge N := by unfold charge; positivity
  have heps : (N:ℝ)^(-(739/1000:ℝ))≤coreRadius β N := by
    unfold coreRadius
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (neg_le_neg hβ.2)
  have hRdir : 0≤scRdir N := by unfold scRdir scRf powScale; positivity
  have hp : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have H : L.I.h*charge N^2*(N:ℝ)*scRdir N*scTau N ≤
      ((N:ℝ)^(-(1/5000:ℝ)))*likelihoodScale N*L.I.d^3*coreRadius β N*scBf N := by
    calc
      _ ≤ sch1 N*charge N^2*(N:ℝ)*scRdir N*scTau N := by
        gcongr <;> positivity
      _ ≤ ((N:ℝ)^(-(1/5000:ℝ)))*likelihoodScale N*scd1 N^3*((N:ℝ)^(-(739/1000:ℝ)))*scBf N := by
        unfold sch1 charge scRdir scRf scTau scd1 scBf powScale likelihoodScale
        rw [←Real.rpow_neg_one]
        conv_lhs => rw [←Real.rpow_one (N:ℝ)]
        simp only [←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn]
        apply Real.rpow_le_rpow_of_exponent_le hn₁
        norm_num [eta]
      _ ≤ _ := by gcongr <;> positivity
  unfold tiny
  apply (le_div_iff₀ hτ).mpr
  have H' := mul_le_mul_of_nonneg_right H (show 0≤L.I.h/(L.I.d^3*(coreRadius β N*scBf N)) by positivity)
  field_simp [hd₀.ne',hε.ne',hb.ne'] at H' ⊢
  convert H' using 1 <;> ring

end ChaosF.Proofs
