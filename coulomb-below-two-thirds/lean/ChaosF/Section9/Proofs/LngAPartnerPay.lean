module

public import ChaosF.Section9.Proofs.LngAPartnerGrid
public import ChaosF.Section9.Proofs.LngAPartnerScale

/-! # Charging two additional catalogue entries to the confidence term -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9

lemma lngA_partner_pay {N : ℕ} {P : Pm} {κ C : ℝ} (hk : P.κ = κ) (hc : 0 < C)
    (hp : 3 * C ≤ P.C) (hlog : 1 ≤ likelihoodScale N / logScale N)
    {A : Finset VisitTest} {r V : ℝ} {L : ℕ} (ha : A.card ≤ L)
    {x q M : ℝ} (hm : 0 ≤ M)
    (hy : x ≤ C * (((A.disjSum (({r} : Finset ℝ).disjSum {V})).card : ℝ) +
      likelihoodScale N / logScale N + (N : ℝ) ^ (κ / 4) * q))
    (hq : (N : ℝ) ^ (κ / 4) * q ≤ (N : ℝ) ^ κ * M) :
    x ≤ cap (N := N) P L M := by
  rw [cap, hk]
  have hl : (A.card : ℝ) ≤ L := by exact_mod_cast ha
  have hm' := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) κ) hm
  have hlog' := zero_le_one.trans hlog
  simp only [Finset.card_disjSum,Finset.card_singleton,Nat.cast_add,Nat.cast_one] at hy
  refine hy.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity)))
  rw [mul_comm 3, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith only [hl,hq,hm',hlog,Nat.cast_nonneg (α := ℝ) L]

end ChaosF.Proofs
