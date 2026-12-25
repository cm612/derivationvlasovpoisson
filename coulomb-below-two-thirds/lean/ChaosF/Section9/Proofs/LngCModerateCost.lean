module

public import ChaosF.Section9.Proofs.LngCPushCost
public import ChaosF.Section9.Proofs.LongParams

/-! # Moderate visit costs at a dyadic level -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set

theorem lngC_mod_cost {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (D' x : ℝ)
    (L : Finset VisitTest) (hL : FinalList P D D' x L) :
    (∑ τ ∈ L, τ.mean) ≤ (∑ τ ∈ L, cost τ) ∧
    (∑ τ ∈ L, cost τ) ≤ (P.Lv N * sc (xT + x) N) ^ 2 *
      (P.Lv N * (D.k * (sc xD N / D') * (sc xT N * (charge N / D.ε) / sc xD N))) := by
  constructor
  · refine Finset.sum_le_sum fun τ hτ => ?_
    have hcost := (lngC_push_nonneg hN (hL.ok τ hτ).1).2
    calc
      τ.mean = cost τ * min 1 (τ.U ^ 3) := by unfold VisitTest.mean cost; ring
      _ ≤ cost τ * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hcost
      _ = cost τ := mul_one _
  · let b := P.Lv N * sc (xT + x) N
    calc
      _ ≤ ∑ τ ∈ L, b ^ 2 * (τ.len * τ.U) := by
        refine Finset.sum_le_sum fun τ hτ => ?_
        have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        have hmin := Real.rpow_pos_of_pos hp (-(P.m : ℝ))
        have hok := (hL.ok τ hτ).1
        have hB := hmin.trans_le (hok.poly τ.B (by simp)).1
        have hU := hmin.trans_le (hok.poly τ.U (by simp)).1
        have hlen := (div_pos hB hU).trans_le hok.mesh
        have hb : τ.B ≤ b := (hL.ok τ hτ).2.1
        rw [cost, mul_comm (τ.len * τ.U)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB.le hb 2) (mul_nonneg hlen.le hU.le)
      _ = b ^ 2 * ∑ τ ∈ L, τ.len * τ.U := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hL.mass (sq_nonneg b)

theorem lngC_mod_vel_cost {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (hβ : BetaRange D.β) (_hk : 0 ≤ D.k) (hk' : D.k ≤ P.CR * likelihoodScale N)
    (hCR : P.CR ≤ (N : ℝ) ^ P.κ) (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000)
    (D' : ℝ) (hD' : 0 < D') (x : ℝ) (hx : x ∈ Icc xe xD)
    (b : ℝ) (hb : b ≤ xVs x + 1 / 100000) (L : Finset VisitTest)
    (hL : FinalList P D D' x L) :
    N * (∑ τ ∈ L, cost τ) * sc b N ^ 3 ≤ (N : ℝ) ^ (-(3 * P.κ)) * (sc xD N / D') := by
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
  let Q := sc xD N / D'
  have hQ : 0 ≤ Q := div_nonneg (hpos _).le hD'.le
  have hcost := (lngC_mod_cost hN P D D' x L hL).2
  calc
    _ ≤ N * ((P.Lv N * sc (xT + x) N) ^ 2 * (P.Lv N * (D.k * Q * F))) * sc b N ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hp.le) (pow_nonneg (hpos _).le _)
    _ ≤ N * ((P.Lv N * sc (xT + x) N) ^ 2 *
        (P.Lv N * (((N : ℝ) ^ P.κ * likelihoodScale N) * Q * F))) * sc b N ^ 3 := by
      have hV := (hpos b).le
      gcongr
    _ = (N * ((P.Lv N * sc (xT + x) N) ^ 2 *
        (P.Lv N * (((N : ℝ) ^ P.κ * likelihoodScale N) * F))) * sc b N ^ 3) * Q := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ hQ
      have hlevel := (level_exponents_proof x hx).2.2.2.2.2.1
      unfold F Pm.Lv sc charge S3.Block.ε coreRadius likelihoodScale
      rw [← Real.rpow_neg_one]
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      simp only [← Real.rpow_sub hp, ← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le]
      apply Real.rpow_le_rpow_of_exponent_le hN₁
      unfold S3.ep at hlevel
      linarith [hβ.2, hκ.2, hb]

end ChaosF.Proofs
