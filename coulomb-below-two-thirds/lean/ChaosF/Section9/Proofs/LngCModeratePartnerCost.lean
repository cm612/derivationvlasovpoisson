module

public import ChaosF.Section9.Proofs.LngCModerateCost
public import ChaosF.Section9.Proofs.LongParams

/-! # The partner cost with a variable threshold -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set

theorem lngC_mod_partner_cost {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (hβ : BetaRange D.β) (D' : ℝ) (hk : 0 ≤ (D.k * (sc xD N / D'))) (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000)
    (x : ℝ) (hx : x ∈ Icc xe xD) (L : Finset VisitTest) (hL : FinalList P D D' x L)
    (b : ℝ) (hb : b ≤ xVp x + 1 / 1000) (d w : ℝ)
    (hd : (d = xD ∧ w = 0) ∨ (d = xf ∧ w = xrho)) :
    sc w N * ((N * ∑ τ ∈ L, τ.mean) * (N * sc xT N * sc (xT + d) N ^ 2 * sc b N ^ 4)) ≤
      (N : ℝ) ^ (-(3 * P.κ)) * (D.k * (sc xD N / D')) := by
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn := zero_lt_one.trans_le hN₁
  have hs (y : ℝ) : 0 < sc y N := Real.rpow_pos_of_pos hn _
  have hdw : w + 2 * d ≤ 2 * xD := by
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [xrho, xf, xD, xT, xs, eta]
  let F := sc xT N * (charge N / D.ε) / sc xD N
  let M := (P.Lv N * sc (xT + x) N) ^ 2 * (P.Lv N * ((D.k * (sc xD N / D')) * F))
  obtain ⟨hmean, hcost⟩ := lngC_mod_cost hN P D D' x L hL
  have hlevel := (level_exponents_proof x hx).2.2.2.2.2.2.1
  calc
    _ ≤ sc w N * ((N * M) * (N * sc xT N * sc (xT + d) N ^ 2 * sc b N ^ 4)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmean.trans hcost) hn.le)
          (mul_nonneg (mul_nonneg (mul_nonneg hn.le (hs xT).le) (sq_nonneg _))
            (pow_nonneg (hs b).le _))) (hs w).le
    _ = (((N : ℝ) ^ 2 * sc w N) * ((P.Lv N * sc (xT + x) N) ^ 2 * (P.Lv N * F)) *
        (sc xT N * sc (xT + d) N ^ 2 * sc b N ^ 4)) * (D.k * (sc xD N / D')) := by dsimp only [M]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hk
      unfold Pm.Lv F sc charge S3.Block.ε coreRadius
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast (N : ℝ) 2]
      simp only [← Real.rpow_sub hn, ← Real.rpow_add hn, ← Real.rpow_mul_natCast hn.le]
      exact Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith [hβ.2, hκ.2])

end ChaosF.Proofs
