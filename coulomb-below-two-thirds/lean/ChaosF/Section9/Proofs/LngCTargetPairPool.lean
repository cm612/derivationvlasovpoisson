module

public import ChaosF.Section9.Proofs.LngCTargetPairCost
public import ChaosF.Section9.Proofs.LngCPushUnion
public import ChaosF.Section9.Proofs.LngATwoUnion

/-! # Summing first-tube costs over a pooled final catalogue -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc eH)
open S9 Set Classical

theorem lngC_target_pair_pool {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (hβ : BetaRange D.β) (hk : 0 ≤ D.k) (hk' : D.k ≤ P.CR * likelihoodScale N)
    (hCR : 16 * P.CR ≤ (N : ℝ) ^ P.κ) (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000)
    (D' : ℝ) (hD' : sc (eH - 1 / 1000) N ≤ D')
    (b : ℝ) (S : Finset ℝ) (hs : (S.card : ℝ) ≤ sc P.κ N)
    (hx : ∀ x ∈ S, x ∈ Icc xe xD ∧ x - 1 / 10000 ≤ b)
    (L : ℝ → Finset VisitTest) (hL : ∀ x ∈ S, FinalList P D D' x (L x))
    (A : Finset VisitTest)
    (hA : ∀ τ ∈ A, LOk P D τ ∧ cost τ ≤ sc (3 * xT + 2 * (xf + 1 / 1000)) N) :
    N * (∑ τ ∈ A, ∑ σ ∈ S.biUnion L, τ.meanSharp (sc (xT + b - xD) N) σ) ≤ (A.card : ℝ) := by
  let ρ := sc (xT + b - xD) N
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hp _
  have hpos (σ : VisitTest) (hok : LOk P D σ) : 0 ≤ σ.U ∧ 0 ≤ σ.len := by
    have hmin := Real.rpow_pos_of_pos hp (-(P.m : ℝ))
    have hB := hmin.trans_le (hok.poly σ.B (by simp)).1
    have hU := hmin.trans_le (hok.poly σ.U (by simp)).1
    exact ⟨hU.le, (div_pos hB hU).le.trans hok.mesh⟩
  have hrow (τ : VisitTest) (hτ : τ ∈ A) :
      N * (∑ σ ∈ S.biUnion L, τ.meanSharp ρ σ) ≤ 1 := by
    obtain ⟨hok, hc⟩ := hA τ hτ
    obtain ⟨hU, hlen⟩ := hpos τ hok
    have hnonneg (x : ℝ) (hxs : x ∈ S) (σ : VisitTest) (hσ : σ ∈ L x) :
        0 ≤ τ.meanSharp ρ σ := by
      obtain ⟨hU', hlen'⟩ := hpos σ ((hL x hxs).ok σ hσ).1
      exact lngA_meanSharp_nonneg hρ τ σ hlen hlen' hU hU'
    calc
      _ ≤ (N : ℝ) * ∑ x ∈ S, ∑ σ ∈ L x, τ.meanSharp ρ σ :=
        mul_le_mul_of_nonneg_left (lngC_push_union S L (τ.meanSharp ρ) hnonneg) hp.le
      _ = ∑ x ∈ S, (N : ℝ) * ∑ σ ∈ L x, τ.meanSharp ρ σ := Finset.mul_sum ..
      _ ≤ (N : ℝ) ^ (-(2 * P.κ)) := by
        refine (lngC_push_sum hN P.κ 1 zero_le_one S hs _ (fun x hxs => ?_)).trans_eq (mul_one _)
        rw [mul_one]
        simpa only [ρ, neg_mul] using lngC_target_pair_cost hN P D hβ hk hk' hCR hκ D' hD' b x
          (hx x hxs).1 (hx x hxs).2 (L x) (hL x hxs) τ hok hc
      _ ≤ _ := Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith [hκ.1])
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum hrow).trans_eq (by simp)

end ChaosF.Proofs
