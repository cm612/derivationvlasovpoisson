module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

@[expose] public section

namespace ChaosF.Proofs

private theorem out_allowance_div_mod_inj {a b n : ℕ}
    (hdiv : a / n = b / n) (hmod : a % n = b % n) : a = b := by
  calc
    a = a % n + n * (a / n) := (Nat.mod_add_div a n).symm
    _ = b % n + n * (b / n) := by rw [hmod, hdiv]
    _ = b := Nat.mod_add_div b n

/-- A fixed quotient accounts for at most one block of indices. -/
theorem out_allowance_card (t n j : ℕ) (hn : 0 < n) :
    ((Finset.range t).filter fun i => i / n = j).card ≤ n := by
  refine le_trans ?_ (Finset.card_range n).le
  apply Finset.card_le_card_of_injOn (fun i => i % n)
  · intro i _
    exact Finset.mem_range.mpr (Nat.mod_lt i hn)
  · intro a ha b hb hab
    exact out_allowance_div_mod_inj
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab

/-- A fixed auxiliary quotient accounts for at most one subblock of indices. -/
theorem out_allowance_aux_card (t n j m k : ℕ) (_hn : 0 < n) (hm : 0 < m) :
    ((Finset.range t).filter fun i => i / n = j ∧ (i % n) / m = k).card ≤ m := by
  refine le_trans ?_ (Finset.card_range m).le
  apply Finset.card_le_card_of_injOn (fun i => (i % n) % m)
  · intro i _
    exact Finset.mem_range.mpr (Nat.mod_lt (i % n) hm)
  · intro a ha b hb hab
    obtain ⟨had, ham⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hbd, hbm⟩ := (Finset.mem_filter.mp hb).2
    exact out_allowance_div_mod_inj (had.trans hbd.symm)
      (out_allowance_div_mod_inj (ham.trans hbm.symm) hab)

end ChaosF.Proofs
