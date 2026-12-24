module

public import ChaosF.Section3.Proofs.HistoryCont
public import ChaosF.Section3.Proofs.RegBasicRef
public import ChaosF.Section3.Proofs.RegSeparationInt

/-! # Part F, Section 3: auxiliary facts for the regular cross integrals (prefix `rx_`, helper part)

Measurability of the partner sets, and the integrals of the partner-restricted forces. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

/-- Membership in the regular partner set, unfolded. -/
lemma rx_mem_partners (D : Block N) (H : Entries N) {u : ℝ} {i j : Fin N} :
    j ∈ H.partners D u i ↔ (j ∉ H.cur D u ∧ j ∉ D.grp i ∧ ¬ H.Displaced D u j ∧ D.r u i j ≤ sc eb N) :=
  ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩

/-- The set of times at which `j` is a regular partner of `i`, intersected with `[0, tf]`, is measurable. -/
lemma rx_partner_meas (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (H : Entries N)
    (hrange : ∀ i < H.len, H.time i ∈ Icc 0 D.tf) (i j : Fin N) :
    MeasurableSet (Icc 0 D.tf ∩ {u | j ∈ H.partners D u i}) := by
  by_cases hg : j ∈ D.grp i
  · have he : Icc 0 D.tf ∩ {u | j ∈ H.partners D u i} = ∅ := by
      ext u
      constructor
      · rintro ⟨-, h⟩; exact (((rx_mem_partners D H).1 h).2.1 hg).elim
      · intro h; exact h.elim
    rw [he]; exact MeasurableSet.empty
  · by_cases hk : D.kind j = Cls.secondary
    · have he : Icc 0 D.tf ∩ {u | j ∈ H.partners D u i} =
          (Icc 0 D.tf ∩ {u | j ∉ H.cur D u}) ∩ (Icc 0 D.tf ∩ {u | D.r u i j ≤ sc eb N}) := by
        ext u
        simp only [mem_inter_iff, mem_setOf_eq, rx_mem_partners, Entries.Displaced, hg, hk, ne_eq, not_true_eq_false,
          false_and, not_false_eq_true, and_true]
        tauto
      rw [he]
      exact ((measurableSet_Icc.inter (mem_cur_meas D H j).compl).inter
        (closed_r D hD hN i j (sc eb N)).measurableSet)
    · have he : Icc 0 D.tf ∩ {u | j ∈ H.partners D u i} =
          ((Icc 0 D.tf ∩ {u | j ∉ H.cur D u}) ∩ (Icc 0 D.tf ∩ {u | D.r u i j ≤ sc eb N})) \
            ((Icc 0 D.tf ∩ {u | j ∉ H.cur D u}) ∩ (Icc 0 D.tf ∩ {u | D.δ₀ j ≤ H.Amax D u j})) := by
        ext u
        simp only [mem_inter_iff, mem_setOf_eq, mem_diff, rx_mem_partners, Entries.Displaced, hg, hk, ne_eq,
          not_false_eq_true]
        tauto
      rw [he]
      refine MeasurableSet.diff ((measurableSet_Icc.inter (mem_cur_meas D H j).compl).inter
        (closed_r D hD hN i j (sc eb N)).measurableSet) ?_
      exact ((measurableSet_Icc.inter (mem_cur_meas D H j).compl).inter
        (closed_amax D hD hN H hrange j (D.δ₀ j)).measurableSet)

end ChaosF.Proofs
