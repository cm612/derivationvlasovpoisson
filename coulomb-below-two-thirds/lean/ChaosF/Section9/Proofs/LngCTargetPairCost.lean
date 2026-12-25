module

public import ChaosF.Section9.Proofs.LngCModerateCost
public import ChaosF.Section3.Proofs.RbFasterA

/-! # The two-visit cost when the first path comes from the target catalogue -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc eH)
open S9 Set

theorem lngC_target_pair_cost {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (hβ : BetaRange D.β) (hk : 0 ≤ D.k) (hk' : D.k ≤ P.CR * likelihoodScale N)
    (hCR : 16 * P.CR ≤ (N : ℝ) ^ P.κ) (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000)
    (D' : ℝ) (hD' : sc (eH - 1 / 1000) N ≤ D') (b x : ℝ) (hx : x ∈ Icc xe xD)
    (hb : x - 1 / 10000 ≤ b)
    (L : Finset VisitTest) (hL : FinalList P D D' x L) (τ : VisitTest) (hτ : LOk P D τ)
    (hc : cost τ ≤ sc (3 * xT + 2 * (xf + 1 / 1000)) N) :
    N * (∑ σ ∈ L, τ.meanSharp (sc (xT + b - xD) N) σ) ≤ (N : ℝ) ^ (-3 * P.κ) := by
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn := zero_lt_one.trans_le hN₁
  have hs (e : ℝ) : 0 < sc e N := Real.rpow_pos_of_pos hn _
  let ρ := sc (xT + b - xD) N
  let Q := sc xD N / D'
  let F := sc xT N * (charge N / D.ε) / sc xD N
  let M := (N : ℝ) * (sc (3 * xT + 2 * (xf + 1 / 1000)) N / ρ ^ 3) *
    ((P.Lv N * sc (xT + x) N) ^ 2 * (P.Lv N * F))
  have ha : 0 < D' := (hs _).trans_le hD'
  have hQ : 0 ≤ Q := div_nonneg (hs _).le ha.le
  have hQ' : Q ≤ sc (xD - (eH - 1 / 1000)) N := by
    calc
      _ ≤ sc xD N / sc (eH - 1 / 1000) N := div_le_div_of_nonneg_left (hs _).le (hs _) hD'
      _ = _ := by unfold sc; rw [← Real.rpow_sub hn]
  have hk16 : 16 * D.k ≤ (N : ℝ) ^ P.κ * likelihoodScale N := by
    have hpq : 0 ≤ likelihoodScale N := Real.rpow_nonneg hn.le _
    exact ((mul_le_mul_of_nonneg_left hk' (by norm_num)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hCR hpq)
  have hM : 0 ≤ M := by
    unfold M F ρ Pm.Lv sc charge S3.Block.ε coreRadius
    positivity
  have hpos (σ : VisitTest) (hok : LOk P D σ) : 0 ≤ σ.U ∧ 0 ≤ σ.len := by
    have hp := Real.rpow_pos_of_pos hn (-(P.m : ℝ))
    have hB := hp.trans_le (hok.poly σ.B (by simp)).1
    have hU := hp.trans_le (hok.poly σ.U (by simp)).1
    exact ⟨hU.le, (div_pos hB hU).le.trans hok.mesh⟩
  have hτpos := hpos τ hτ
  have hterm (σ : VisitTest) (hσ : σ ∈ L) :
      τ.meanSharp ρ σ ≤ (8 * cost τ / ρ ^ 3) * cost σ := by
    have hσpos := hpos σ (hL.ok σ hσ).1
    refine (rf_meanSharp_le ρ (hs _) τ σ hτpos.2 hσpos.2
      hτpos.1 hσpos.1).trans_eq ?_
    unfold cost
    ring
  calc
    _ ≤ (N : ℝ) * (∑ σ ∈ L, (8 * cost τ / ρ ^ 3) * cost σ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hn.le
    _ = (N : ℝ) * ((8 * cost τ / ρ ^ 3) * (∑ σ ∈ L, cost σ)) := congrArg ((N : ℝ) * ·) (Finset.mul_sum ..).symm
    _ ≤ (N : ℝ) * ((8 * cost τ / ρ ^ 3) *
          ((P.Lv N * sc (xT + x) N) ^ 2 * (P.Lv N * (D.k * Q * F)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (lngC_mod_cost hN P D D' x L hL).2
        (div_nonneg (mul_nonneg (by norm_num) (lngC_push_nonneg hN hτ).2)
          (pow_nonneg (hs _).le _))) hn.le
    _ ≤ (N : ℝ) * ((8 * sc (3 * xT + 2 * (xf + 1 / 1000)) N / ρ ^ 3) *
          ((P.Lv N * sc (xT + x) N) ^ 2 * (P.Lv N * (D.k * Q * F)))) := by
      have hLv : 0 ≤ P.Lv N := Real.rpow_nonneg hn.le _
      have hρ : 0 ≤ ρ := (hs _).le
      have hF : 0 ≤ F := by unfold F sc charge S3.Block.ε coreRadius; positivity
      gcongr
    _ = M * ((8 * D.k) * Q) := by dsimp only [M]; ring
    _ ≤ M * (((N : ℝ) ^ P.κ * likelihoodScale N) * sc (xD - (eH - 1 / 1000)) N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul ((by linarith [hk] : 8 * D.k ≤ 16 * D.k).trans hk16) hQ' hQ
        (mul_nonneg (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hn.le _))) hM
    _ ≤ _ := by
      have hxe := hx.1
      unfold M F ρ Pm.Lv sc charge S3.Block.ε coreRadius likelihoodScale
      rw [← Real.rpow_neg_one]
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      simp only [← Real.rpow_sub hn, ← Real.rpow_add hn, ← Real.rpow_mul_natCast hn.le]
      apply Real.rpow_le_rpow_of_exponent_le hN₁
      norm_num [xT, xf, xD, xe, eH, eta] at hxe ⊢
      linarith [hβ.2, hκ.2, hb]

end ChaosF.Proofs
