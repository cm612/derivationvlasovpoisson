module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Matchings: a lower bound for the partition function

For a bipartite graph on `ι × κ` with edge weights `w ≥ 0`, the matching partition function
`Z(s) = ∑_{m matching} ∏_{e ∈ m} s w_e` (Heilmann-Lieb) satisfies `Z(s)' = ∑_e w_e Z_{free at e}(s)`.
If all row and column sums of `w` are at most `J ≤ 1/2`, then `Z(s)' ≥ (1 - 2sJ)(∑ w) Z(s)`,
and integrating gives `exp ((1/2) ∑ w) ≤ Z(1)` (`exp_le_Zfun_one`).
-/

@[expose] public section

namespace VPFPChaos



open Real Finset
open scoped Classical

set_option linter.unusedSectionVars false

section Matchings

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A matching: no two distinct edges share a vertex (first or second coordinate). -/
def IsMatching (m : Finset (ι × κ)) : Prop :=
  ∀ e ∈ m, ∀ f ∈ m, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2

/-- The finite family of all matchings between `ι` and `κ`. -/
noncomputable def matchings : Finset (Finset (ι × κ)) :=
  Finset.univ.filter (fun m => IsMatching m)

/-- `m` avoids both the first vertex `i` and the second vertex `j`. -/
def FreeAt (i : ι) (j : κ) (m : Finset (ι × κ)) : Prop :=
  ∀ f ∈ m, f.1 ≠ i ∧ f.2 ≠ j

/-- The matching partition function `Z(s) = ∑_m ∏_{e ∈ m} s w_e`. -/
noncomputable def Zfun (w : ι → κ → ℝ) (s : ℝ) : ℝ :=
  ∑ m ∈ matchings, ∏ e ∈ m, s * w e.1 e.2

/-- The partition function over matchings avoiding both ends of `(i, j)`. -/
noncomputable def Zfree (w : ι → κ → ℝ) (i : ι) (j : κ) (s : ℝ) : ℝ :=
  ∑ m ∈ matchings.filter (FreeAt i j), ∏ e ∈ m, s * w e.1 e.2

/-- The derivative `Z'(s) = ∑_e w_e Z_{free at e}(s)`. -/
noncomputable def Dfun (w : ι → κ → ℝ) (s : ℝ) : ℝ :=
  ∑ e : ι × κ, w e.1 e.2 * Zfree w e.1 e.2 s

/-- Membership in the family of matchings. -/
lemma mem_matchings {m : Finset (ι × κ)} : m ∈ (matchings : Finset (Finset (ι × κ))) ↔ IsMatching m := by
  simp [matchings]

/-- The empty set of edges is a matching. -/
lemma isMatching_empty : IsMatching (∅ : Finset (ι × κ)) := by
  intro e he; simp at he

/-- Removing an edge from a matching gives a matching. -/
lemma isMatching_erase {m : Finset (ι × κ)} (hm : IsMatching m) (e : ι × κ) :
    IsMatching (m.erase e) := by
  intro g hg h hh hne
  exact hm g (Finset.mem_of_mem_erase hg) h (Finset.mem_of_mem_erase hh) hne

/-- Adding an edge that avoids the vertices of a matching gives a matching. -/
lemma isMatching_insert {m : Finset (ι × κ)} (hm : IsMatching m) {e : ι × κ}
    (hfree : FreeAt e.1 e.2 m) :
    IsMatching (insert e m) := by
  intro g hg h hh hne
  rcases Finset.mem_insert.1 hg with rfl | hg'
  · rcases Finset.mem_insert.1 hh with rfl | hh'
    · exact absurd rfl hne
    · exact ⟨fun h1 => (hfree h hh').1 h1.symm, fun h1 => (hfree h hh').2 h1.symm⟩
  · rcases Finset.mem_insert.1 hh with rfl | hh'
    · exact hfree g hg'
    · exact hm g hg' h hh' hne

/-- At `s = 0` only the empty matching contributes. -/
lemma Zfun_zero (w : ι → κ → ℝ) : Zfun w 0 = 1 := by
  unfold Zfun
  rw [Finset.sum_eq_single (∅ : Finset (ι × κ))]
  · simp
  · intro m _ hm
    obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.1 hm
    apply Finset.prod_eq_zero he
    simp
  · intro h
    exact absurd (mem_matchings.2 isMatching_empty) h

/-- Products of nonnegative weights are nonnegative. -/
lemma prod_nonneg_of {s : ℝ} (hs : 0 ≤ s) {w : ι → κ → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (m : Finset (ι × κ)) : 0 ≤ ∏ e ∈ m, s * w e.1 e.2 :=
  Finset.prod_nonneg fun e _ => mul_nonneg hs (hw e.1 e.2)

/-- `Z(s) ≥ 1` for `s ≥ 0` and nonnegative weights (the empty matching). -/
lemma one_le_Zfun {s : ℝ} (hs : 0 ≤ s) {w : ι → κ → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    1 ≤ Zfun w s := by
  unfold Zfun
  have h := Finset.single_le_sum (f := fun m : Finset (ι × κ) => ∏ e ∈ m, s * w e.1 e.2)
    (fun m _ => prod_nonneg_of hs hw m) (mem_matchings.2 isMatching_empty)
  simpa using h

/-- Matchings avoiding both ends of an edge carry at most the total mass. -/
lemma Zfree_le {s : ℝ} (hs : 0 ≤ s) {w : ι → κ → ℝ} (hw : ∀ i j, 0 ≤ w i j) (i : ι) (j : κ) :
    Zfree w i j s ≤ Zfun w s :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun m _ _ => prod_nonneg_of hs hw m)


/-- Matchings containing a fixed edge `f` carry mass at most `s w_f Z(s)`. -/
lemma sum_through_edge_le {s : ℝ} (hs : 0 ≤ s) {w : ι → κ → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (f : ι × κ) :
    ∑ m ∈ matchings, (if f ∈ m then ∏ e ∈ m, s * w e.1 e.2 else 0) ≤ s * w f.1 f.2 * Zfun w s := by
  rw [← Finset.sum_filter]
  have h1 : ∀ m ∈ matchings.filter (fun m => f ∈ m),
      ∏ e ∈ m, s * w e.1 e.2 = (s * w f.1 f.2) * ∏ e ∈ m.erase f, s * w e.1 e.2 := by
    intro m hm
    rw [← Finset.mul_prod_erase m (fun e => s * w e.1 e.2) (Finset.mem_filter.1 hm).2]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hs (hw _ _))
  unfold Zfun
  have hinj : Set.InjOn (fun m : Finset (ι × κ) => m.erase f) ↑(matchings.filter (fun m => f ∈ m)) := by
    intro m1 hm1 m2 hm2 heq
    have heq' : m1.erase f = m2.erase f := heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hm1 hm2
    have e1 := Finset.insert_erase hm1.2
    have e2 := Finset.insert_erase hm2.2
    calc m1 = insert f (m1.erase f) := e1.symm
      _ = insert f (m2.erase f) := by rw [heq']
      _ = m2 := e2
  have key : ∑ m ∈ matchings.filter (fun m => f ∈ m), ∏ e ∈ m.erase f, s * w e.1 e.2
      = ∑ m' ∈ (matchings.filter (fun m => f ∈ m)).image (fun m => m.erase f),
          ∏ e ∈ m', s * w e.1 e.2 := by
    rw [Finset.sum_image hinj]
  rw [key]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m' hm'
    rw [Finset.mem_image] at hm'
    obtain ⟨m, hm, rfl⟩ := hm'
    exact mem_matchings.2 (isMatching_erase (mem_matchings.1 (Finset.mem_filter.1 hm).1) f)
  · intro m' _ _
    exact prod_nonneg_of hs hw m'

/-- Total weight of the edges meeting a fixed row or column is at most `2J`. -/
lemma touch_sum_le {w : ι → κ → ℝ} (hw : ∀ i j, 0 ≤ w i j) {J : ℝ} (i : ι) (j : κ)
    (hrow : ∑ j', w i j' ≤ J) (hcol : ∑ i', w i' j ≤ J) :
    ∑ g ∈ (Finset.univ.filter (fun g : ι × κ => g.1 = i ∨ g.2 = j)), w g.1 g.2 ≤ 2 * J := by
  rw [Finset.sum_filter]
  have hpt : ∀ g : ι × κ, (if g.1 = i ∨ g.2 = j then w g.1 g.2 else 0)
      ≤ (if g.1 = i then w g.1 g.2 else 0) + (if g.2 = j then w g.1 g.2 else 0) := by
    intro g
    by_cases h1 : g.1 = i <;> by_cases h2 : g.2 = j <;> simp [h1, h2, hw i j]
  calc ∑ g : ι × κ, (if g.1 = i ∨ g.2 = j then w g.1 g.2 else 0)
      ≤ ∑ g : ι × κ, ((if g.1 = i then w g.1 g.2 else 0) + (if g.2 = j then w g.1 g.2 else 0)) :=
        Finset.sum_le_sum fun g _ => hpt g
    _ = (∑ j', w i j') + ∑ i', w i' j := by
        rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp [Finset.sum_ite_eq']
    _ ≤ 2 * J := by linarith


/-- Derivative of `s ↦ ∏_{e ∈ m} s c_e` (product rule over a finset). -/
lemma hasDerivAt_prod_mul_const {α : Type*} [DecidableEq α] (c : α → ℝ) (m : Finset α) (s : ℝ) :
    HasDerivAt (fun x : ℝ => ∏ e ∈ m, x * c e)
      (∑ e ∈ m, (∏ g ∈ m.erase e, s * c g) * c e) s := by
  induction m using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Finset.sum_empty]; exact hasDerivAt_const _ _
  | insert a m ha ih =>
    have hA : HasDerivAt (fun x : ℝ => x * c a) (c a) s := by
      simpa using (hasDerivAt_id s).mul_const (c a)
    have hprod := hA.mul ih
    simp only [Finset.prod_insert ha]
    convert hprod using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have hsum : ∑ e ∈ m, (∏ g ∈ (insert a m).erase e, s * c g) * c e
        = (s * c a) * ∑ e ∈ m, (∏ g ∈ m.erase e, s * c g) * c e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      have hne : a ≠ e := fun h => ha (h ▸ he)
      have hnot : a ∉ m.erase e := fun h => ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hne, Finset.prod_insert hnot]
      ring
    rw [hsum]
    ring

/-- Re-indexing: matchings through `e`, with `e` removed, are the matchings avoiding both ends of `e`. -/
lemma erase_sum_eq_Zfree (w : ι → κ → ℝ) (s : ℝ) (e : ι × κ) :
    ∑ m ∈ matchings.filter (fun m => e ∈ m), ∏ g ∈ m.erase e, s * w g.1 g.2
      = Zfree w e.1 e.2 s := by
  unfold Zfree
  refine Finset.sum_nbij' (fun m => m.erase e) (fun m => insert e m) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hmat, he⟩ := Finset.mem_filter.1 hm
    refine Finset.mem_filter.2 ⟨mem_matchings.2 (isMatching_erase (mem_matchings.1 hmat) e), ?_⟩
    intro f hf
    have hfm := Finset.mem_of_mem_erase hf
    have hne := Finset.ne_of_mem_erase hf
    have := mem_matchings.1 hmat e he f hfm (fun h => hne h.symm)
    exact ⟨this.1.symm, this.2.symm⟩
  · intro m hm
    obtain ⟨hmat, hfree⟩ := Finset.mem_filter.1 hm
    refine Finset.mem_filter.2 ⟨mem_matchings.2 (isMatching_insert (mem_matchings.1 hmat) hfree),
      Finset.mem_insert_self _ _⟩
  · intro m hm
    exact Finset.insert_erase (Finset.mem_filter.1 hm).2
  · intro m hm
    have hnot : e ∉ m := by
      intro he
      have := (Finset.mem_filter.1 hm).2 e he
      exact this.1 rfl
    exact Finset.erase_insert hnot
  · intro m _
    rfl

/-- Exchanging the order of summation in the derivative of `Z`. -/
lemma sum_comm_matching (w : ι → κ → ℝ) (s : ℝ) :
    ∑ m ∈ matchings, ∑ e ∈ m, (∏ g ∈ m.erase e, s * w g.1 g.2) * w e.1 e.2 = Dfun w s := by
  unfold Dfun
  rw [Finset.sum_comm' (t' := (Finset.univ : Finset (ι × κ)))
    (s' := fun e => matchings.filter (fun m => e ∈ m))]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_mul, erase_sum_eq_Zfree w s e]
    ring
  · intro m e
    simp only [Finset.mem_filter, Finset.mem_univ, and_true]

/-- `Z` has derivative `Dfun w s` at every point. -/
lemma hasDerivAt_Zfun (w : ι → κ → ℝ) (s : ℝ) : HasDerivAt (Zfun w) (Dfun w s) s := by
  have h := HasDerivAt.fun_sum (u := (matchings : Finset (Finset (ι × κ))))
    (fun m _ => hasDerivAt_prod_mul_const (fun e : ι × κ => w e.1 e.2) m s)
  rw [← sum_comm_matching w s]
  exact h


/-- Matchings meeting the vertices `i` or `j` have total weight at most `s · 2J · Z(s)`. -/
lemma Zfree_lower {s : ℝ} (hs : 0 ≤ s) {w : ι → κ → ℝ} (hw : ∀ i j, 0 ≤ w i j) {J : ℝ}
    (hrow : ∀ i, ∑ j, w i j ≤ J) (hcol : ∀ j, ∑ i, w i j ≤ J) (i : ι) (j : κ) :
    Zfun w s - Zfree w i j s ≤ s * (2 * J) * Zfun w s := by
  set T : Finset (ι × κ) := Finset.univ.filter (fun g : ι × κ => g.1 = i ∨ g.2 = j) with hT
  have hsplit : Zfun w s - Zfree w i j s
      = ∑ m ∈ matchings.filter (fun m => ¬ FreeAt i j m), ∏ e ∈ m, s * w e.1 e.2 := by
    unfold Zfun Zfree
    rw [← Finset.sum_filter_add_sum_filter_not matchings (FreeAt i j)]
    ring
  have hbound_m : ∀ m ∈ matchings.filter (fun m => ¬ FreeAt i j m),
      ∏ e ∈ m, s * w e.1 e.2 ≤ ∑ g ∈ T, (if g ∈ m then ∏ e ∈ m, s * w e.1 e.2 else 0) := by
    intro m hm
    obtain ⟨g, hg, hgm⟩ : ∃ g ∈ m, g.1 = i ∨ g.2 = j := by
      have hm2 := (Finset.mem_filter.1 hm).2
      unfold FreeAt at hm2
      push_neg at hm2
      obtain ⟨f, hf, h⟩ := hm2
      exact ⟨f, hf, by
        by_cases h1 : f.1 = i
        · exact Or.inl h1
        · exact Or.inr (h h1)⟩
    have hgT : g ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hgm⟩
    calc ∏ e ∈ m, s * w e.1 e.2 = (if g ∈ m then ∏ e ∈ m, s * w e.1 e.2 else 0) := by simp [hg]
      _ ≤ ∑ g' ∈ T, (if g' ∈ m then ∏ e ∈ m, s * w e.1 e.2 else 0) :=
        Finset.single_le_sum (f := fun g' => if g' ∈ m then ∏ e ∈ m, s * w e.1 e.2 else 0)
          (fun g' _ => by
            split_ifs
            · exact prod_nonneg_of hs hw m
            · exact le_rfl) hgT
  have hnonneg : ∀ m : Finset (ι × κ), 0 ≤ ∑ g ∈ T, (if g ∈ m then ∏ e ∈ m, s * w e.1 e.2 else 0) :=
    fun m => Finset.sum_nonneg fun g _ => by
      split_ifs
      · exact prod_nonneg_of hs hw m
      · exact le_rfl
  have hZ0 : 0 ≤ Zfun w s := by linarith [one_le_Zfun hs hw]
  have step : Zfun w s - Zfree w i j s ≤ ∑ g ∈ T, s * w g.1 g.2 * Zfun w s := by
    rw [hsplit]
    calc ∑ m ∈ matchings.filter (fun m => ¬ FreeAt i j m), ∏ e ∈ m, s * w e.1 e.2
        ≤ ∑ m ∈ matchings.filter (fun m => ¬ FreeAt i j m),
            ∑ g ∈ T, (if g ∈ m then ∏ e ∈ m, s * w e.1 e.2 else 0) := Finset.sum_le_sum hbound_m
      _ ≤ ∑ m ∈ matchings, ∑ g ∈ T, (if g ∈ m then ∏ e ∈ m, s * w e.1 e.2 else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun m _ _ => hnonneg m)
      _ = ∑ g ∈ T, ∑ m ∈ matchings, (if g ∈ m then ∏ e ∈ m, s * w e.1 e.2 else 0) := Finset.sum_comm
      _ ≤ ∑ g ∈ T, s * w g.1 g.2 * Zfun w s :=
          Finset.sum_le_sum fun g _ => sum_through_edge_le hs hw g
  have hT2 : ∑ g ∈ T, s * w g.1 g.2 * Zfun w s ≤ s * (2 * J) * Zfun w s := by
    calc ∑ g ∈ T, s * w g.1 g.2 * Zfun w s = (s * Zfun w s) * ∑ g ∈ T, w g.1 g.2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ => by ring
      _ ≤ (s * Zfun w s) * (2 * J) :=
          mul_le_mul_of_nonneg_left (touch_sum_le hw i j (hrow i) (hcol j)) (mul_nonneg hs hZ0)
      _ = s * (2 * J) * Zfun w s := by ring
  linarith [step, hT2]


/-- The derivative bound `Z'(s) ≥ (1 - 2 s J) (∑ w) Z(s)` for `s ≥ 0`. -/
lemma Dfun_ge {s : ℝ} (hs : 0 ≤ s) {w : ι → κ → ℝ} (hw : ∀ i j, 0 ≤ w i j) {J : ℝ}
    (hrow : ∀ i, ∑ j, w i j ≤ J) (hcol : ∀ j, ∑ i, w i j ≤ J) :
    (1 - 2 * s * J) * (∑ g : ι × κ, w g.1 g.2) * Zfun w s ≤ Dfun w s := by
  unfold Dfun
  have hlow : ∀ e : ι × κ, (1 - 2 * s * J) * Zfun w s ≤ Zfree w e.1 e.2 s := by
    intro e
    have := Zfree_lower hs hw hrow hcol e.1 e.2
    nlinarith [this]
  have hsplit : (1 - 2 * s * J) * (∑ g : ι × κ, w g.1 g.2) * Zfun w s
      = ∑ e : ι × κ, w e.1 e.2 * ((1 - 2 * s * J) * Zfun w s) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hsplit]
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hlow e) (hw _ _)

/-- Lower bound `Z(1) ≥ exp (W (1 - J))`, hence `Z(1) ≥ exp (W / 2)` for `J ≤ 1/2`. -/
theorem exp_le_Zfun_one {w : ι → κ → ℝ} (hw : ∀ i j, 0 ≤ w i j) {J : ℝ} (hJ : J ≤ 1 / 2)
    (hrow : ∀ i, ∑ j, w i j ≤ J) (hcol : ∀ j, ∑ i, w i j ≤ J) :
    Real.exp ((1 / 2) * ∑ i, ∑ j, w i j) ≤ Zfun w 1 := by
  set W := ∑ g : ι × κ, w g.1 g.2 with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun g _ => hw _ _
  have hWsum : ∑ i, ∑ j, w i j = W := by
    rw [hW, Fintype.sum_prod_type]
  set φ : ℝ → ℝ := fun x => -(W * (x - J * x ^ 2)) with hφdef
  set G : ℝ → ℝ := fun x => Zfun w x * Real.exp (φ x) with hGdef
  have hφ : ∀ x, HasDerivAt φ (-(W * (1 - 2 * J * x))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x - J * x ^ 2) (1 - J * (2 * x)) x := by
      have h := (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).const_mul J)
      convert h using 1
      simp
    have h2 := (h1.const_mul W).neg
    convert h2 using 1
    ring
  have hG : ∀ x, HasDerivAt G (Dfun w x * Real.exp (φ x)
      + Zfun w x * (Real.exp (φ x) * (-(W * (1 - 2 * J * x))))) x :=
    fun x => (hasDerivAt_Zfun w x).mul ((hφ x).exp)
  have hmono : MonotoneOn G (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact fun x _ => (hG x).continuousAt.continuousWithinAt
    · exact fun x _ => (hG x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hG x).deriv]
      have hD := Dfun_ge hx.1.le hw hrow hcol
      have hnn : 0 ≤ Real.exp (φ x) * (Dfun w x - (1 - 2 * x * J) * W * Zfun w x) :=
        mul_nonneg (Real.exp_pos _).le (by linarith)
      have e : Dfun w x * Real.exp (φ x)
          + Zfun w x * (Real.exp (φ x) * (-(W * (1 - 2 * J * x))))
          = Real.exp (φ x) * (Dfun w x - (1 - 2 * x * J) * W * Zfun w x) := by ring
      rw [e]
      exact hnn
  have hle : G 0 ≤ G 1 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hG0 : G 0 = 1 := by
    simp [hGdef, hφdef, Zfun_zero]
  have hG1 : G 1 = Zfun w 1 * Real.exp (-(W * (1 - J))) := by
    simp [hGdef, hφdef]
  rw [hG0, hG1] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (W * (1 - J))).le
  have hcancel : Zfun w 1 * Real.exp (-(W * (1 - J))) * Real.exp (W * (1 - J)) = Zfun w 1 := by
    rw [mul_assoc, ← Real.exp_add]
    simp
  rw [hcancel, one_mul] at hmul
  have hhalf : (1 / 2) * W ≤ W * (1 - J) := by nlinarith
  rw [hWsum]
  calc Real.exp ((1 / 2) * W) ≤ Real.exp (W * (1 - J)) := Real.exp_le_exp.2 hhalf
    _ ≤ Zfun w 1 := hmul

end Matchings

end VPFPChaos
