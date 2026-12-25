module

public import ChaosF.Section9.Proofs.LngCModerateTwoCost
public import ChaosF.Section9.Proofs.LngCModerateCap

/-! # Counting moderately large impulses from two separated visits -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest eH live sc)
open S9 Set Classical

theorem lngC_mod_two {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (hm : 2 ≤ P.m) (hβ : BetaRange D.β) (hk : 0 ≤ D.k) (hk' : D.k ≤ P.CR * likelihoodScale N)
    (hCR : 16 * P.CR ≤ (N : ℝ) ^ P.κ) (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000)
    (hC : 0 < P.C) (hl : logScale N ≤ (N : ℝ) ^ P.κ) (hp : TwoVisit P D)
    (D' : ℝ) (hD' : sc (eH - 1 / 1000) N ≤ D') (hK : likelihoodScale N ≤ D.k * (sc xD N / D'))
    (x : ℝ) (hx : x ∈ Icc xe xD) (L : Finset VisitTest) (hL : FinalList P D D' x L)
    (A : Finset VisitTest) (hA : ∀ τ ∈ A, LOk P D τ ∧
      τ.B / τ.U ≤ (N : ℝ) ^ (-P.κ) * sc (xT + x - xD) N ∧
      cost τ = (2 * sc xT N) * (P.Lv N * sc (xT + xf) N) ^ 2) :
    ((live D.O fun i => ∃ τ ∈ A, ∃ τ' ∈ L, ∃ u u', sc (xT + x - xD) N ≤ |u - u'| ∧
      Hits P D τ u i ∧ Hits P D τ' u' i).card : ℝ) ≤
      P.C * (2 * A.card + 2 * (D.k * (sc xD N / D') / logScale N)) := by
  let ρ := sc (xT + x - xD) N
  let K := D.k * (sc xD N / D')
  let M := (N : ℝ) * ∑ τ ∈ A, ∑ σ ∈ L, τ.meanSharp ρ σ
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn := zero_lt_one.trans_le hN₁
  have hm' : (2 : ℝ) ≤ P.m := by exact_mod_cast hm
  have hρ : (N : ℝ) ^ (-(P.m : ℝ)) ≤ ρ := by
    apply Real.rpow_le_rpow_of_exponent_le hN₁
    have he := hx.1
    norm_num [xT, xe, xD, eta] at he ⊢
    linarith
  have htest (τ : VisitTest) (hτ : τ ∈ A ∪ L) : LOk P D τ ∧
      τ.B / τ.U ≤ (N : ℝ) ^ (-P.κ) * ρ :=
    (Finset.mem_union.mp hτ).elim (fun h => ⟨(hA τ h).1, (hA τ h).2.1⟩)
      (fun h => ⟨(hL.ok τ h).1, (hL.ok τ h).2.2⟩)
  have hcount := (hp A L ρ hρ htest).1
  have hcost : M ≤ (A.card : ℝ) * (N : ℝ) ^ (-P.κ) := by
    unfold M
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _τ ∈ A, (N : ℝ) ^ (-P.κ) :=
        Finset.sum_le_sum fun τ hτ =>
          lngC_mod_two_cost hN P D hβ hk hk' hCR hκ D' hD' x hx L hL τ (hA τ hτ).1 (hA τ hτ).2.2
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmean : (N : ℝ) ^ P.κ * M ≤ A.card := by
    refine (mul_le_mul_of_nonneg_left hcost (Real.rpow_nonneg hn.le _)).trans_eq ?_
    rw [mul_left_comm, ← Real.rpow_add hn, add_neg_cancel, Real.rpow_zero, mul_one]
  have hK₀ : 0 ≤ K := (Real.rpow_nonneg hn.le _).trans hK
  have hcard := lngC_mod_final_card hN P hκ.1 hl D D' x L hL hK₀
  have hlik : likelihoodScale N / logScale N ≤ K / logScale N :=
    div_le_div_of_nonneg_right hK (zero_le_one.trans (st_logScale_one hN))
  refine hcount.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  linarith

end ChaosF.Proofs
