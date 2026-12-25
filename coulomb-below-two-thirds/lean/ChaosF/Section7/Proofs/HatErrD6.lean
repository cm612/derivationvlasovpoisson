module

public import ChaosF.Section7.Proofs.HatErrB

/-! # hat_error splitting of the sum over `univ.erase i` (see hatbrief, job H6) -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

namespace S7

open S6

/-- Split a sum over `univ.erase i` into the list part `S₀.erase i` and the omitted part `S₀ᶜ`. -/
theorem hte_sum_split {N : ℕ} (S₀ : Finset (Fin N)) (i : Fin N) (hi : i ∈ S₀) (f : Fin N → ℝ) :
    ∑ l ∈ Finset.univ.erase i, f l = ∑ l ∈ S₀.erase i, f l + ∑ l ∈ S₀ᶜ, f l := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun l => l ∈ S₀)]
  have e1 : (Finset.univ.erase i).filter (fun l => l ∈ S₀) = S₀.erase i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
  have e2 : (Finset.univ.erase i).filter (fun l => ¬ l ∈ S₀) = S₀ᶜ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_compl]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun hx => h (hx ▸ hi), h⟩
  rw [e1, e2]

/-- The complement of a list containing `i` is unchanged by erasing `i`. -/
theorem hte_compl_erase {N : ℕ} (S₀ : Finset (Fin N)) (i : Fin N) (hi : i ∈ S₀) :
    S₀ᶜ.erase i = S₀ᶜ :=
  Finset.erase_eq_of_notMem (by simpa using hi)

end S7

end ChaosF
