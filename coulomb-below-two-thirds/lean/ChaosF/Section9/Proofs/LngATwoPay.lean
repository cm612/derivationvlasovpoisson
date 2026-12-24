module

public import ChaosF.Section9.Proofs.LngATwoGrid
public import ChaosF.Section9.Proofs.LngATwoUnion

/-! # Cardinality and mean errors in the joint catalogue -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set Classical

lemma lngA_two_pay {N : ℕ} {P : Pm} {κ C : ℝ} (hk : P.κ = κ) (hc : 0 < C)
    (hp : 3 * C ≤ P.C) (hlog : 1 ≤ likelihoodScale N / logScale N)
    {A B : Finset VisitTest} {D' : ℝ} {L R : ℕ} (ha : A.card ≤ L) (hb : B.card ≤ R)
    {x y q M : ℝ} (hm : 0 ≤ M) (hxy : x ≤ y)
    (hy : y ≤ C * (((A.disjSum (B.disjSum {D'})).card : ℝ) + likelihoodScale N / logScale N +
      (N : ℝ) ^ (κ / 2) * q))
    (hq : (N : ℝ) ^ (κ / 2) * q ≤ (N : ℝ) ^ κ * M + 1) :
    x ≤ cap (N := N) P (L + R) M := by
  rw [cap, hk]
  have hl : (A.card : ℝ) ≤ L := by exact_mod_cast ha
  have hr : (B.card : ℝ) ≤ R := by exact_mod_cast hb
  have hm' := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) κ) hm
  have hlog' := zero_le_one.trans hlog
  rw [Finset.card_disjSum, Finset.card_disjSum, Finset.card_singleton] at hy
  push_cast at hy
  refine hxy.trans (hy.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity))))
  rw [mul_comm 3, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith only [hl,hr,hq,hm',hlog,Nat.cast_nonneg (α := ℝ) L,Nat.cast_nonneg (α := ℝ) R]

lemma lngA_two_grid_nonneg {N m : ℕ} (hN : 2 ≤ N)
    {φ : ℝ → ℝ → Phase → Phase} {t₀ d : ℝ} (hd : 0 < d) {A B : Finset VisitTest}
    (h : ∀ τ ∈ A ∪ B, lngA_GridOk φ t₀ (sc xT N) N m τ ∧ τ.B / τ.U ≤ d / 8) :
    0 ≤ ∑ τ ∈ A, ∑ τ' ∈ B, τ.meanSharp d τ' := by
  refine Finset.sum_nonneg fun τ hτ => Finset.sum_nonneg fun τ' hτ' => ?_
  obtain ⟨hl,hu,_⟩ := lngA_grid_ok_facts hN (h τ (Finset.mem_union_left _ hτ)).1
  obtain ⟨hl',hu',_⟩ := lngA_grid_ok_facts hN (h τ' (Finset.mem_union_right _ hτ')).1
  exact lngA_meanSharp_nonneg hd τ τ' hl hl' hu.le hu'.le

end ChaosF.Proofs
