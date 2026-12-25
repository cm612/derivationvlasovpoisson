module

public import ChaosF.Section9.Proofs.LngALocal

/-! # Counting mark entries and individual group additions -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open S9 Classical

theorem lngC_conc_marks {N : ℕ} (D : Block N) (H : Entries N)
    (hH : IsHistory D H) (hO : Closed D D.O) (m₀ : ℕ)
    (hsize : ∀ i, i ∉ D.O → (grp D i).card ≤ m₀)
    {n : ℕ} {t : ℝ} (hn : n ≤ H.len) (ht : ∀ i < n, H.time i ≤ t) :
    ((enteredBy D H (ByMark D H) n).card : ℝ) ≤
      (m₀ : ℝ) * ((Finset.univ.filter fun j => Marked D H n t j ∧ j ∉ D.O).card : ℝ) := by
  let M := Finset.univ.filter fun j => Marked D H n t j ∧ j ∉ D.O
  have hsub : enteredBy D H (ByMark D H) n ⊆ M.biUnion (grp D) := by
    intro x hx
    simp only [enteredBy, min_eq_left hn, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_range] at hx
    obtain ⟨i, ⟨hi, j, hj, hjm⟩, hxi⟩ := hx
    have hjO : j ∉ D.O := fun hjO =>
      hH.new i (hi.trans_le hn) (Finset.mem_union_left _
        (hO j hjO (lngA_mem_grp_symm D hj)))
    obtain ⟨n', hn', u', hu', hm⟩ := hjm
    have hjm' : Marked D H n t j := ⟨n', hn'.trans hi.le, u', hu'.trans (ht i hi), hm⟩
    exact Finset.mem_biUnion.mpr ⟨j, by simp [M, hjm', hjO], by
      rw [lngA_grp_eq D hj]
      exact hxi⟩
  have hcard : (enteredBy D H (ByMark D H) n).card ≤ m₀ * M.card := calc
    _ ≤ (M.biUnion (grp D)).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ M, (grp D j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ M, m₀ := Finset.sum_le_sum fun j hj => hsize j (Finset.mem_filter.mp hj).2.2
    _ = _ := by simpa [Finset.sum_const, smul_eq_mul, mul_comm]
  exact_mod_cast hcard

theorem lngC_conc_succ {N : ℕ} (D : Block N) (H : Entries N)
    (hH : IsHistory D H) (_hO : Closed D D.O) (m₀ : ℕ)
    (hsize : ∀ i, i ∉ D.O → (grp D i).card ≤ m₀) {n : ℕ} (hn : n < H.len) :
    ((before D H (n + 1)).card : ℝ) ≤ ((before D H n).card : ℝ) + m₀ := by
  have hrep : H.rep n ∉ D.O := fun h => hH.new n hn (Finset.mem_union_left _ h)
  have hbefore : before D H (n + 1) = before D H n ∪ grp D (H.rep n) := by
    simp only [before, min_eq_left hn.le, min_eq_left (Nat.succ_le_of_lt hn),
      Finset.range_add_one, Finset.biUnion_insert, Finset.union_assoc]
    rw [Finset.union_comm (grp D (H.rep n))]
  rw [hbefore]
  have hcard := (Finset.card_union_le (before D H n) (grp D (H.rep n))).trans
    (Nat.add_le_add_left (hsize _ hrep) _)
  exact_mod_cast hcard

end ChaosF.Proofs
