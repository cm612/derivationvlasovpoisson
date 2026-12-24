module

public import ChaosF.Section3.Proofs.RegSecA
public import ChaosF.Section3.Proofs.EncGeom
public import ChaosF.Section3.WorkDefs

/-! # Part F, Section 3: the hypotheses of the sparse lemma on a prefix (FILE MkDataA, prefix `mk_`)

The analytic inputs `Sparse.sparse_part` and `Work.fixed_bounds` enter as explicit Props `SparsePartStmt`, `FixedStmt`, with the
bodies of the theorems.  Here: the interior system of the labels `A` with the exterior acceleration `Work.acc` (`mk_sys`), and the
identity of the current set with the members of the fixed set before the entry (`mk_cur`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical

/-- The statement of `Sparse.sparse_part` (Section3/Sparse.lean), as a Prop. -/
def SparsePartStmt : Prop :=
  ∀ (ζ : ℝ → ℝ), Cutoff ζ → ∀ (ν c C₀ C₁ : ℝ), 0 < ν → 0 < c → 0 < C₀ → 0 < C₁ → ∀ m mf : ℕ,
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ P : Sparse.Params, P.ν = ν → P.Admissible N c C₁ m →
      ∀ tf ∈ Icc 0 (2 * P.H), ∀ (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos),
        Sparse.Given ζ P A entry γ f tf C₀ m →
          Sparse.sparseSum ζ P A entry γ tf (logScale N ^ mf * P.Rflat N) ≤ (N : ℝ) ^ (-c') * P.k

/-- The statement of `Work.fixed_bounds` (Section3/WorkBounds.lean), as a Prop. -/
def FixedStmt : Prop :=
  ∀ (ζ : ℝ → ℝ), Cutoff ζ → ∀ (Δ C₀ : ℝ), sigmaStar < Δ → 0 < C₀ → ∀ D : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Work.Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ)
      (γ : ℝ → Config N) (tf : ℝ), Work.Data ζ P Δ C₀ D A entry γ tf → Work.FixedBounds ζ P A γ tf (C * logScale N ^ m)

namespace Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

/-- On the labels of `A`, the exterior acceleration of `Work.acc` is the one of `rsa_ext`. -/
lemma mk_acc_eq (D : Block N) (A : Finset (Fin N)) {i : Fin N} (hi : i ∈ A) (u : ℝ) :
    Work.acc D.ζ D.ε A (D.γ u) i = rsa_ext D A u i := by
  have hs : Finset.univ.filter (fun l : Fin N => l ∉ A ∧ l ≠ i) = Finset.univ \ A := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, fun e => h (by rw [e]; exact hi)⟩
  unfold Work.acc rsa_ext
  rw [hs]

/-- **The interior system with the exterior acceleration `Work.acc`**: the labels of `A` on `[0,t]`. -/
lemma mk_sys (D : Block N) (hD : D.Physical T pad f) (hN : 2 ≤ N) (A : Finset (Fin N)) {t : ℝ}
    (ht0 : 0 ≤ t) (htf : t ≤ D.tf) :
    Sparse.IsSystem D.ζ D.ε A 0 t D.γ (fun u i => Work.acc D.ζ D.ε A (D.γ u) i) := by
  have h := rsa_isSystem D hD hN A ht0 htf
  refine ⟨h.distinct, h.position, fun i hi s hs => ?_, fun i hi => ?_⟩
  · exact (h.velocity i hi s hs).congr_deriv (by rw [mk_acc_eq D A hi s])
  · exact (h.exterior i hi).congr (fun s _ => mk_acc_eq D A hi s)

/-- **The members of the fixed set are the current set**: for `u < t` on a prefix `(n,t)` of a history, the labels of `before n` which have entered by `u`
are exactly the current labels at `u`. -/
lemma mk_cur (D : Block N) (H : Entries N) (hH : H.IsHistory D) {n : ℕ} {t u : ℝ} (hc : H.Current D n t) (hu0 : 0 ≤ u) (hut : u < t)
    (htf : t ≤ D.tf) :
    Sparse.members (H.before D n) (H.entry D) u = H.cur D u := by
  have hu : u ≤ D.tf := hut.le.trans htf
  unfold Entries.Current at hc
  obtain ⟨-, -, -, -, hcn⟩ := hc
  ext j
  simp only [Sparse.members, Finset.mem_filter]
  by_cases hj : j ∈ D.O
  · have he : H.entry D j = 0 := by unfold Entries.entry; rw [if_pos hj]
    have hcur : j ∈ H.cur D u := by unfold Entries.cur; exact Finset.mem_union_left _ hj
    have hbef : j ∈ H.before D n := by unfold Entries.before; exact Finset.mem_union_left _ hj
    exact ⟨fun _ => hcur, fun _ => ⟨hbef, by rw [he]; exact hu0⟩⟩
  · have hcur_iff : j ∈ H.cur D u ↔ H.entry D j ≤ u := by
      constructor
      · intro h
        by_contra hl
        exact (rg_notmem_cur_iff D H j hu).2 ⟨hj, not_le.1 hl⟩ h
      · intro h
        by_contra h'
        exact not_le.2 ((rg_notmem_cur_iff D H j hu).1 h').2 h
    rw [hcur_iff]
    constructor
    · exact fun h => h.2
    · intro he
      refine ⟨?_, he⟩
      have hex : ∃ i < H.len, j ∈ D.grp (H.rep i) ∧ H.time i ≤ u := by
        by_contra hno
        push_neg at hno
        exact absurd he (not_le.2 ((rg_entry_lt_iff D H j hu hj).2 hno))
      obtain ⟨i, hil, hjg, hti⟩ := hex
      have hin : i < n := by
        by_contra hc'
        push_neg at hc'
        have hnl : n < H.len := lt_of_le_of_lt hc' hil
        have h1 := hH.mono n i hc' hil
        have h2 := hcn hnl
        linarith
      unfold Entries.before
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (lt_min hin hil), hjg⟩)

end Proofs

end ChaosF
