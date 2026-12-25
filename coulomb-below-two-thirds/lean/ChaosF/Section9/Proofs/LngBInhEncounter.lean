module

public import ChaosF.Section9.Proofs.LngALocal

/-! # Part F, Section 9: witness and group count for encounter entries (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Classical

theorem lngB_inh_encounter_card {N : ℕ} {D : Block N} {H : Entries N} (hH : IsHistory D H)
    {m₀ : ℕ} (hsize : ∀ i, i ∉ D.O → (grp D i).card ≤ m₀) (n : ℕ) :
    ((enteredBy D H (ByEncounter D H) n).card : ℝ) ≤
      (m₀ : ℝ) * (((Finset.range (min n H.len)).filter (ByEncounter D H)).card : ℝ) := by
  let S := (Finset.range (min n H.len)).filter (ByEncounter D H)
  have hcard : (enteredBy D H (ByEncounter D H) n).card ≤ m₀ * S.card := by
    calc
      _ ≤ ∑ i ∈ S, (grp D (H.rep i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ S, m₀ := by
        refine Finset.sum_le_sum fun i hi => hsize (H.rep i) ?_
        have hlt := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans_le (min_le_right n H.len)
        intro hO
        exact hH.new i hlt (Finset.mem_union_left _ hO)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact_mod_cast hcard

theorem lngB_inh_encounter_witness {N : ℕ} {D : Block N} {H : Entries N} (hH : IsHistory D H)
    (hO : Closed D D.O) {α : ℕ} (ha : α < H.len) (he : ByEncounter D H α) :
    ∃ j ∈ grp D (H.rep α), j ∉ before D H α ∧
      ∃ i ∈ before D H α, D.r (H.time α) i j ≤ sc (xT + xr) N ∧ D.w (H.time α) i j ≤ sc xr N := by
  rcases hH.cause α ha with hm | ⟨_, j, hj, hr | ht⟩
  · exact (he.1 hm).elim
  · refine ⟨j, hj, ?_, hr⟩
    intro hb
    have hrep : H.rep α ∈ grp D j := lngA_mem_grp_symm D hj
    exact hH.new α ha (lngA_before_closed D H hO α j hb hrep)
  · exact (he.2 ⟨he.1, j, hj, ht⟩).elim


end ChaosF.Proofs
