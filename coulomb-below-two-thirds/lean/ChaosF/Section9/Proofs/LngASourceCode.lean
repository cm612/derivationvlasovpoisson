module

public import ChaosF.Section9.Proofs.LngASourceGrid
public import ChaosF.Section9.Proofs.LngASourceMeas

/-! # Decoding a catalogue entry for the common source relation -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest Set Classical

def lngA_srel {α : Type} (φ : ℝ → ℝ → Phase → Phase) (t₀ H K : ℝ)
    (s : Finset (α ⊕ VisitTest ⊕ ℝ ⊕ ℝ ⊕ ℝ)) : Set (Phase × Phase) :=
  {p | ∃ r ∈ s.toRight.toRight.toLeft, ∃ d ∈ s.toRight.toRight.toRight.toLeft,
    p ∈ lngA_source_rel φ t₀ H K r (d / 2) s.toRight.toLeft}

lemma lngA_srel_eq {α : Type} (φ : ℝ → ℝ → Phase → Phase) (t₀ H K y d V : ℝ)
    (A : Finset α) (L : Finset VisitTest) :
    lngA_srel φ t₀ H K (lngA_scode A L y d V) = lngA_source_rel φ t₀ H K y (d/2) L := by
  simp [lngA_srel,lngA_scode]

lemma lngA_source_pay {N : ℕ} {P : Pm} {κ C : ℝ} (hk : P.κ = κ) (hc : 0 < C)
    (hp : 4 * C ≤ P.C) (hlog : 1 ≤ likelihoodScale N / logScale N)
    {α : Type} {A : Finset α} {B : Finset VisitTest} {y d V : ℝ} {L R : ℕ}
    (ha : A.card ≤ L) (hb : B.card ≤ R)
    {x q M : ℝ} (hm : 0 ≤ M)
    (hy : x ≤ C * (((lngA_scode A B y d V).card : ℝ) +
      likelihoodScale N / logScale N + (N : ℝ) ^ (κ / 4) * q))
    (hq : (N : ℝ) ^ (κ / 4) * q ≤ (N : ℝ) ^ κ * M) :
    x ≤ cap (N := N) P (L + R) M := by
  rw [cap, hk]
  have hl : (A.card : ℝ) ≤ L := by exact_mod_cast ha
  have hm' := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) κ) hm
  have hlog' := zero_le_one.trans hlog
  simp only [lngA_scode,Finset.card_disjSum,Finset.card_singleton,Nat.cast_add,Nat.cast_one] at hy
  refine hy.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity)))
  rw [mul_comm 4, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have hr : (B.card : ℝ) ≤ R := by exact_mod_cast hb
  linarith only [hl,hr,hq,hm',hlog,Nat.cast_nonneg (α := ℝ) L,Nat.cast_nonneg (α := ℝ) R]

end ChaosF.Proofs
