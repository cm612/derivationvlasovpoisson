module

public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.S7
open Finset

/-- A finite catalogue of possible trimmed unions costs at most the
number of subfamilies of size at most the trimming budget. -/
theorem signed_union_catalogue {ι : Type*} [DecidableEq ι] (tests : Finset ι) (p : ℕ) :
    (tests.powerset.filter fun E => E.card ≤ p).card ≤ (p+1)*(tests.card+1)^p := by
  classical
  have he : (tests.powerset.filter fun E => E.card ≤ p) =
      (range (p+1)).biUnion (fun k => tests.powersetCard k) := by
    ext E
    simp only [mem_filter,mem_powerset,mem_biUnion,mem_range,mem_powersetCard]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨E.card,by omega,h₁,rfl⟩
    · rintro ⟨k,hk,h₁,rfl⟩
      exact ⟨h₁,by omega⟩
  rw [he]
  calc
    _ ≤ ∑ k ∈ range (p+1), (tests.powersetCard k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ range (p+1), (tests.card+1)^p := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.card_powersetCard]
      refine (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans ?_)
      exact Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hk; omega)
    _ = _ := by simp

end ChaosF.S7
