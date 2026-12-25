module

public import ChaosF.Section9.Proofs.LngCModerateRecord
public import ChaosF.Section3.Proofs.SparseCells

/-! # Summing the moderate contact counts over the levels -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest live)
open S9 Classical

theorem lngC_mod_sum {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (L : ℝ → Finset VisitTest) (S : Finset ℝ) (hS : ∀ x, x ∈ S ↔ IsLvl N x)
    (C B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) (hs : (S.card : ℝ) ≤ C * logScale N)
    (h : ∀ x, IsLvl N x →
      ((live D.O fun i => ∃ j, j ∉ D.O ∧ i ≠ j ∧ lngC_mod_contact P D x (L x) i j).card : ℝ) ≤
        B * (K / logScale N)) :
    ((live D.O fun i => ∃ x, IsLvl N x ∧ ∃ j, j ∉ D.O ∧ i ≠ j ∧
      lngC_mod_contact P D x (L x) i j).card : ℝ) ≤ C * B * K := by
  let F := fun x => live D.O fun i => ∃ j, j ∉ D.O ∧ i ≠ j ∧ lngC_mod_contact P D x (L x) i j
  have hsub : (live D.O fun i => ∃ x, IsLvl N x ∧ ∃ j, j ∉ D.O ∧ i ≠ j ∧
      lngC_mod_contact P D x (L x) i j) ⊆ S.biUnion F := by
    intro i hi
    obtain ⟨_, hiO, x, hx, j, hjO, hne, hij⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_biUnion.mpr ⟨x, (hS x).mpr hx, ?_⟩
    let Q := fun a : Fin N => ∃ b, b ∉ D.O ∧ a ≠ b ∧ lngC_mod_contact P D x (L x) a b
    let dec : DecidablePred (fun a => a ∉ D.O ∧ Q a) :=
      fun a => @instDecidableAnd (a ∉ D.O) (Q a) inferInstance (Classical.propDecidable _)
    exact (@Finset.mem_filter _ _ dec Finset.univ i).mpr ⟨Finset.mem_univ _, hiO, j, hjO, hne, hij⟩
  have hl := zero_lt_one.trans_le (st_logScale_one hN)
  calc
    _ ≤ ((S.biUnion F).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ ∑ x ∈ S, ((F x).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s := S) (t := F))
    _ ≤ ∑ _x ∈ S, B * (K / logScale N) := Finset.sum_le_sum fun x hx => h x ((hS x).mp hx)
    _ = (S.card : ℝ) * (B * (K / logScale N)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C * logScale N) * (B * (K / logScale N)) :=
      mul_le_mul_of_nonneg_right hs (mul_nonneg hB (div_nonneg hK hl.le))
    _ = _ := by field_simp [hl.ne']

end ChaosF.Proofs
