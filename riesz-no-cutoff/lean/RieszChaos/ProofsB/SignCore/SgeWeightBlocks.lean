module

public import RieszChaos.ProofsB.SignCore.SgeWeightRow
public import Mathlib.Data.Fintype.Sum

/-! # Contracting the marked labels of each block -/

@[expose] public section

open Filter
open scoped Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- Labels outside the marked blocks. -/
abbrev SgeOther {N r : ℕ} (blocks : Fin r → SignBlock N) :=
  { i : Fin N // ∀ e, i ∉ (blocks e).indices }

def sgeVertexMarks {N r : ℕ} (blocks : Fin r → SignBlock N) :
    Fin r ⊕ SgeOther blocks → Finset (Fin N)
  | .inl e => (blocks e).indices
  | .inr i => {i.val}

theorem sge_vertexMarks_disjoint {N r : ℕ} {blocks : Fin r → SignBlock N}
    (hd : SignBlocksDisjoint blocks) :
    Pairwise fun p q => Disjoint (sgeVertexMarks blocks p) (sgeVertexMarks blocks q) := by
  intro p q hpq
  cases p with
  | inl e =>
    cases q with
    | inl a => exact hd (fun h => hpq (congrArg Sum.inl h))
    | inr j =>
      rw [Finset.disjoint_right]
      intro i hi
      rw [sgeVertexMarks, Finset.mem_singleton] at hi
      simpa only [hi, sgeVertexMarks] using j.property e
  | inr i =>
    cases q with
    | inl a =>
      rw [Finset.disjoint_left]
      intro j hj
      rw [sgeVertexMarks, Finset.mem_singleton] at hj
      simpa only [hj, sgeVertexMarks] using i.property a
    | inr j =>
      rw [Finset.disjoint_left]
      intro k hk hk'
      rw [sgeVertexMarks, Finset.mem_singleton] at hk hk'
      exact hpq (congrArg Sum.inr (Subtype.ext (hk.symm.trans hk')))

theorem sge_vertexMarks_card_le {N r : ℕ} (blocks : Fin r → SignBlock N)
    (p : Fin r ⊕ SgeOther blocks) : (sgeVertexMarks blocks p).card ≤ 3 := by
  cases p with
  | inl e =>
    change (blocks e).indices.card ≤ 3
    cases blocks e with
    | pair i j _ => exact (Finset.card_insert_le i {j}).trans (by simp)
    | triple i j k _ _ _ _ =>
      refine (Finset.card_insert_le i {j,k}).trans ?_
      have h := Finset.card_insert_le j ({k} : Finset (Fin N))
      simp only [Finset.card_singleton] at h
      omega
  | inr i => simp [sgeVertexMarks]

/-- Cross-block edges sum the weights over their possible representatives.
The diagonal is omitted after contraction. -/
noncomputable def sgeCollapseWeight {N r : ℕ} (blocks : Fin r → SignBlock N)
    (ω : Sym2 (Fin N) → ℝ) : Sym2 (Fin r ⊕ SgeOther blocks) → ℝ :=
  Sym2.lift ⟨fun p q => if p = q then 0 else
    ∑ i ∈ sgeVertexMarks blocks p, ∑ j ∈ sgeVertexMarks blocks q, ω s(i,j), by
    intro p q
    by_cases h : p = q
    · subst q
      rfl
    · dsimp only
      rw [ite_eq_right h, ite_eq_right (Ne.symm h), Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i _ => congrArg ω Sym2.eq_swap⟩

@[simp] theorem sge_collapse_apply {N r : ℕ} (blocks : Fin r → SignBlock N)
    (ω : Sym2 (Fin N) → ℝ) (p q : Fin r ⊕ SgeOther blocks) :
    sgeCollapseWeight blocks ω s(p,q) = if p = q then 0 else
      ∑ i ∈ sgeVertexMarks blocks p, ∑ j ∈ sgeVertexMarks blocks q, ω s(i,j) := rfl

noncomputable def sgeBlockWeight (κ' : ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (Z : Config N) {r : ℕ}
    (blocks : Fin r → SignBlock N) : Sym2 (Fin r ⊕ SgeOther blocks) → ℝ :=
  sgeCollapseWeight blocks (sgeLabelWeight κ' row N Φ s Z)

theorem sge_collapse_nonneg {N r : ℕ} (blocks : Fin r → SignBlock N)
    {ω : Sym2 (Fin N) → ℝ} (hω : ∀ e, 0 ≤ ω e) (e : Sym2 (Fin r ⊕ SgeOther blocks)) :
    0 ≤ sgeCollapseWeight blocks ω e := by
  induction e using Sym2.ind with
  | _ p q =>
      rw [sge_collapse_apply]
      split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hω _

theorem sge_label_le_collapse {N r : ℕ} {blocks : Fin r → SignBlock N}
    {ω : Sym2 (Fin N) → ℝ} (hω : ∀ e, 0 ≤ ω e)
    {p q : Fin r ⊕ SgeOther blocks} (hpq : p ≠ q)
    {i j : Fin N} (hi : i ∈ sgeVertexMarks blocks p) (hj : j ∈ sgeVertexMarks blocks q) :
    ω s(i,j) ≤ sgeCollapseWeight blocks ω s(p,q) := by
  rw [sge_collapse_apply, ite_eq_right hpq]
  exact (Finset.single_le_sum (fun k _ => hω s(i,k)) hj).trans
    (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => hω s(l,k)) hi)

theorem sge_collapse_row {N r : ℕ} {blocks : Fin r → SignBlock N}
    (hd : SignBlocksDisjoint blocks) {ω : Sym2 (Fin N) → ℝ} (hω : ∀ e, 0 ≤ ω e)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrow : ∀ i, ∑ j ∈ Finset.univ.erase i, ω s(i,j) ≤ ρ / 3)
    (p : Fin r ⊕ SgeOther blocks) :
    ∑ q ∈ Finset.univ.erase p, sgeCollapseWeight blocks ω s(p,q) ≤ ρ := by
  let U := Finset.univ.erase p
  let M := sgeVertexMarks blocks
  have hD : Set.PairwiseDisjoint (↑U) M := fun q _ r _ hqr =>
    sge_vertexMarks_disjoint hd hqr
  have hsum : ∑ q ∈ U, sgeCollapseWeight blocks ω s(p,q) =
      ∑ i ∈ M p, ∑ j ∈ U.biUnion M, ω s(i,j) := by
    calc
      _ = ∑ q ∈ U, ∑ i ∈ M p, ∑ j ∈ M q, ω s(i,j) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [sge_collapse_apply, ite_eq_right ((Finset.mem_erase.mp hq).1.symm)]
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_biUnion hD]
  rw [hsum]
  have hsub (i) (hi : i ∈ M p) : U.biUnion M ⊆ Finset.univ.erase i := by
    intro j hj
    obtain ⟨q, hq, hjq⟩ := Finset.mem_biUnion.mp hj
    have hpq := (Finset.mem_erase.mp hq).1.symm
    have hne : j ≠ i := fun e => (Finset.disjoint_left.mp (sge_vertexMarks_disjoint hd hpq))
      hi (e ▸ hjq)
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  calc
    _ ≤ ∑ i ∈ M p, ρ / 3 := Finset.sum_le_sum fun i hi =>
      (Finset.sum_le_sum_of_subset_of_nonneg (hsub i hi) fun j _ _ => hω s(i,j)).trans (hrow i)
    _ = (M p).card * (ρ / 3) := by simp
    _ ≤ 3 * (ρ / 3) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast sge_vertexMarks_card_le blocks p) (by positivity)
    _ = ρ := by ring

theorem sge_edge_of_row {V : Type*} [Fintype V] [DecidableEq V] {ω : Sym2 V → ℝ} {ρ : ℝ}
    (hω : ∀ e, 0 ≤ ω e) (hdiag : ∀ p, ω s(p,p) = 0) (hρ : ρ ≤ 1)
    (hrow : ∀ p, ∑ q ∈ Finset.univ.erase p, ω s(p,q) ≤ ρ) : SgwEdge ω ρ := by
  refine ⟨hω, ?_, hrow⟩
  intro e
  induction e using Sym2.ind with
  | _ p q =>
    by_cases h : p = q
    · subst q
      simp [hdiag]
    · have hq : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩
      exact ((Finset.single_le_sum (fun j _ => hω s(p,j)) hq).trans (hrow p)).trans hρ

/-- The quotient vertex containing a given particle label. -/
noncomputable def sgeVertexOf {N r : ℕ} (blocks : Fin r → SignBlock N) (i : Fin N) :
    Fin r ⊕ SgeOther blocks := by
  classical
  exact if h : ∃ e, i ∈ (blocks e).indices then Sum.inl h.choose
    else Sum.inr ⟨i, fun e he => h ⟨e, he⟩⟩

theorem sge_mem_vertexOf {N r : ℕ} (blocks : Fin r → SignBlock N) (i : Fin N) :
    i ∈ sgeVertexMarks blocks (sgeVertexOf blocks i) := by
  classical
  unfold sgeVertexOf
  split
  · rename_i h
    exact h.choose_spec
  · simp [sgeVertexMarks]

theorem sge_vertexOf_eq {N r : ℕ} {blocks : Fin r → SignBlock N}
    (hd : SignBlocksDisjoint blocks) {i : Fin N} {p : Fin r ⊕ SgeOther blocks}
    (hi : i ∈ sgeVertexMarks blocks p) : sgeVertexOf blocks i = p := by
  by_contra h
  exact (Finset.disjoint_left.mp (sge_vertexMarks_disjoint hd h)) (sge_mem_vertexOf blocks i) hi

theorem sge_label_edge {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} (hrow : IsSignScaleRow row)
    {κ' : ℝ} (hκ : κ' < predictionKappa) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℝ, ∀ Z : Config N,
      SgeRowsGood C α T f χ row flow s N Z →
      SgwEdge (sgeLabelWeight κ' row N flow.Φ s Z)
        ((N : ℝ) ^ (-(predictionKappa - κ') / 2)) := by
  filter_upwards [sge_label_row_decay (flow := flow) (χ := χ) hrow hκ hC,
    eventually_ge_atTop (1 : ℕ)] with N hN hN1 s Z hg
  have hp : (N : ℝ) ^ (-(predictionKappa - κ') / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by linarith)
  apply sge_edge_of_row (sge_labelWeight_nonneg κ' row hN1 flow.Φ s Z) (fun i => by simp) hp
  intro i
  exact (hN s Z hg i).trans (by
    have hn := Real.rpow_nonneg (Nat.cast_nonneg N) (-(predictionKappa - κ') / 2)
    linarith)

theorem sge_block_edge {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} (hrow : IsSignScaleRow row)
    {κ' : ℝ} (hκ : κ' < predictionKappa) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ s : ℝ, ∀ Z : Config N,
      SgeRowsGood C α T f χ row flow s N Z →
      ∀ {r : ℕ} {blocks : Fin r → SignBlock N}, SignBlocksDisjoint blocks →
        SgwEdge (sgeBlockWeight κ' row N flow.Φ s Z blocks)
          ((N : ℝ) ^ (-(predictionKappa - κ') / 2)) := by
  filter_upwards [sge_label_row_decay (flow := flow) (χ := χ) hrow hκ hC,
    eventually_ge_atTop (1 : ℕ)] with N hN hN1 s Z hg r blocks hd
  let ω := sgeLabelWeight κ' row N flow.Φ s Z
  have hp : (N : ℝ) ^ (-(predictionKappa - κ') / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by linarith)
  have hω : ∀ e, 0 ≤ ω e := sge_labelWeight_nonneg κ' row hN1 flow.Φ s Z
  exact sge_edge_of_row (sge_collapse_nonneg blocks hω) (fun p => by simp [sgeBlockWeight]) hp
    (sge_collapse_row hd hω (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hN s Z hg))

#print axioms sgeVertexOf
#print axioms sge_mem_vertexOf
#print axioms sge_vertexOf_eq
#print axioms sge_label_edge
#print axioms sge_block_edge

#print axioms sge_vertexMarks_disjoint
#print axioms sge_vertexMarks_card_le
#print axioms sgeCollapseWeight
#print axioms sge_collapse_apply
#print axioms sgeBlockWeight
#print axioms sge_collapse_nonneg
#print axioms sge_label_le_collapse
#print axioms sge_collapse_row
#print axioms sge_edge_of_row

end RieszChaos.ProofsB
