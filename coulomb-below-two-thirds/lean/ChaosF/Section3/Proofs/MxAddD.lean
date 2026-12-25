module

public import ChaosF.Section3.Proofs.MxDefs
public import ChaosF.Section3.Proofs.MxG2A

/-! # Part F, Section 3: `mixed_impulse`, the family of the additional test (FILE MxAddD, prefix `mxe_`)

`mxe_gE x M` is the sum of the additional test `mx_ge` over the sources of the class, each source `j` being present
up to its first marking `x.tau j`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

variable {N : ℕ}

/-- The test function of one source, as a function on the phase space. -/
noncomputable def mxe_gk (x : mx_Par N) (M : ℕ) : Phase → ℝ :=
  fun z => mx_ge x.vs (sc eW N) (sc eWr N) M x.hh x.A0 x.bb x.D.ε x.s2 z.1 z.2

/-- **The family of the additional test.** -/
noncomputable def mxe_gE (x : mx_Par N) (M : ℕ) : ℝ → Phase → ℝ :=
  mx_fam x.J (mxe_gk x M) x.tau x.X x.V

/-- The first marking lies in `[0, t]`. -/
lemma mxe_tau_mem (x : mx_Par N) (ht : 0 ≤ x.t) (j : Fin N) : x.tau j ∈ Icc 0 x.t := by
  have hbdd : BddBelow ({x.t} ∪ {u | 0 ≤ u ∧ u ≤ x.t ∧ x.H.Marked x.D x.n u j}) := by
    refine ⟨0, fun u hu => ?_⟩
    rcases hu with hu | hu
    · rw [mem_singleton_iff] at hu; rw [hu]; exact ht
    · exact hu.1
  have hne : ({x.t} ∪ {u | 0 ≤ u ∧ u ≤ x.t ∧ x.H.Marked x.D x.n u j}).Nonempty := ⟨x.t, Or.inl rfl⟩
  refine ⟨?_, csInf_le hbdd (Or.inl rfl)⟩
  refine le_csInf hne fun u hu => ?_
  rcases hu with hu | hu
  · rw [mem_singleton_iff] at hu; rw [hu]; exact ht
  · exact hu.1

end ChaosF.Proofs
