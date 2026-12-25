module

public import ChaosF.Section9.Proofs.LngCPushCost
public import ChaosF.Section9.Proofs.LongParams

/-! # The forest cost at one dyadic level -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set

theorem lngC_push_forest_cost {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (hβ : BetaRange D.β) (_hk : 0 ≤ D.k) (hk' : D.k ≤ P.CR * likelihoodScale N)
    (hCR : P.CR ≤ (N : ℝ) ^ P.κ) (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000)
    (x : ℝ) (hx : x ∈ Icc xe xD) (L : Finset VisitTest)
    (hL : FinalList P D (sc xD N) x L) :
    N * (∑ τ ∈ L, cost τ) * sc (xVs x) N ^ 3 ≤ (N : ℝ) ^ (-(3 * P.κ)) := by
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hN₁
  have hpos (y : ℝ) : 0 < sc y N := Real.rpow_pos_of_pos hp _
  let F := sc xT N * (charge N / D.ε) / sc xD N
  have hF : 0 ≤ F := by
    have hε : 0 < D.ε := hpos (-D.β)
    have hq : 0 ≤ charge N := by unfold charge; positivity
    exact div_nonneg (mul_nonneg (hpos _).le (div_nonneg hq hε.le)) (hpos _).le
  have hLv : 0 ≤ P.Lv N := Real.rpow_nonneg hp.le _
  have hkN : D.k ≤ (N : ℝ) ^ P.κ * likelihoodScale N :=
    hk'.trans (mul_le_mul_of_nonneg_right hCR (Real.rpow_nonneg hp.le _))
  have hcost := (lngC_push_cost hN P D x L hL).2
  calc
    _ ≤ N * ((P.Lv N * sc (xT + x) N) ^ 2 * (P.Lv N * (D.k * F))) * sc (xVs x) N ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hp.le) (pow_nonneg (hpos _).le _)
    _ ≤ N * ((P.Lv N * sc (xT + x) N) ^ 2 *
        (P.Lv N * (((N : ℝ) ^ P.κ * likelihoodScale N) * F))) * sc (xVs x) N ^ 3 := by
      have hV := (hpos (xVs x)).le
      gcongr
    _ ≤ _ := by
      have hlevel := (level_exponents_proof x hx).2.2.2.2.2.1
      unfold F Pm.Lv sc charge S3.Block.ε coreRadius likelihoodScale
      rw [← Real.rpow_neg_one]
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      simp only [← Real.rpow_sub hp, ← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le]
      apply Real.rpow_le_rpow_of_exponent_le hN₁
      unfold S3.ep at hlevel
      linarith [hβ.2, hκ.2]

end ChaosF.Proofs
