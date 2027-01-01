module

public import VPFPChaos.Tracking.X2.ForestLeaf
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators

/-!
# X2 forest combinatorics: labelled tuples, spanning forests and cardinal counts

For an ordered `k`-tuple of close pairs `τ : Fin k → trkX2_Pairs N`, this file builds
its initial graph on `Fin N`, chooses a deterministic spanning forest and its
leaf-removal encoding, and records:

* `trkX2_prod_tuple_le_forest`: the tuple weight is dominated by the forest leaf product;
* `trkX2_tupleSupport_card_le_two_mul_forestEdges`: `|support| ≤ 2 * #forest edges`;
* `trkX2_card_subsets_le_pow` and `trkX2_card_tuples_support_le`: the finite cardinal
  estimates for labelled supports;
* the resulting finite sum estimate `trkX2_sum_tuple_budget_le` for `β ^ #forest edges`.

The analytic leaf integration is not repeated here: the connection to
`trkX2_forest_integral_le` is in `ForestLeaf.lean`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Unordered pairs `i < j` of labels in `Fin N`. -/
abbrev trkX2_Pairs (N : ℕ) := {p : Fin N × Fin N // p.1 < p.2}

/-- The unordered edge of a pair `i < j`. -/
noncomputable def trkX2_pairEdge {N : ℕ} (p : trkX2_Pairs N) : Sym2 (Fin N) :=
  s(p.1.1, p.1.2)

/-- Support of a tuple of pairs: all labels occurring in any pair. -/
noncomputable def trkX2_tupleSupport {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    Finset (Fin N) :=
  Finset.univ.biUnion fun t => ({ (τ t).1.1, (τ t).1.2 } : Finset (Fin N))

lemma trkX2_mem_tupleSupport {N k : ℕ} {τ : Fin k → trkX2_Pairs N} {v : Fin N} :
    v ∈ trkX2_tupleSupport τ ↔
      ∃ t : Fin k, v = (τ t).1.1 ∨ v = (τ t).1.2 := by
  classical
  simp [trkX2_tupleSupport, Finset.mem_biUnion]

lemma trkX2_tupleSupport_card_le_two_mul {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    (trkX2_tupleSupport τ).card ≤ 2 * k := by
  classical
  calc (trkX2_tupleSupport τ).card
      ≤ ∑ t : Fin k, (({(τ t).1.1, (τ t).1.2} : Finset (Fin N))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _t : Fin k, 2 := by
        apply Finset.sum_le_sum
        intro t _
        have hne : (τ t).1.1 ≠ (τ t).1.2 := ne_of_lt (τ t).2
        rw [Finset.card_pair hne]
    _ = 2 * k := by
        simp [mul_comm]

/-- The initial graph of a tuple of pairs on all labels `Fin N`. -/
noncomputable def trkX2_tupleGraph {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ ∃ t : Fin k,
    (i = (τ t).1.1 ∧ j = (τ t).1.2) ∨ (i = (τ t).1.2 ∧ j = (τ t).1.1)
  symm := ⟨by
    rintro i j ⟨hne, t, h | h⟩
    · exact ⟨hne.symm, t, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨hne.symm, t, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨by
    rintro i ⟨hne, _⟩
    exact hne rfl⟩

lemma trkX2_tupleGraph_support_eq {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    (trkX2_tupleGraph τ).support.toFinset = trkX2_tupleSupport τ := by
  classical
  ext v
  rw [Set.mem_toFinset, SimpleGraph.mem_support, trkX2_mem_tupleSupport]
  constructor
  · rintro ⟨w, hne, t, h | h⟩
    · exact ⟨t, Or.inl h.1⟩
    · exact ⟨t, Or.inr h.1⟩
  · rintro ⟨t, h | h⟩
    · refine ⟨(τ t).1.2, ?_, t, Or.inl ⟨h, rfl⟩⟩
      rw [h]
      exact ne_of_lt (τ t).2
    · refine ⟨(τ t).1.1, ?_, t, Or.inr ⟨h, rfl⟩⟩
      rw [h]
      exact (ne_of_lt (τ t).2).symm

/-- The finite set of unordered edges appearing in a tuple. -/
noncomputable def trkX2_tupleEdgeFinset {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    Finset (Sym2 (Fin N)) :=
  Finset.univ.image fun t => trkX2_pairEdge (τ t)

lemma trkX2_tupleGraph_edgeFinset_eq {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    (trkX2_tupleGraph τ).edgeFinset = trkX2_tupleEdgeFinset τ := by
  classical
  apply Finset.Subset.antisymm
  · intro z hz
    rw [SimpleGraph.mem_edgeFinset] at hz
    change z ∈ (trkX2_tupleGraph τ).edgeSet at hz
    revert hz
    induction z using Sym2.ind with
    | mk i j =>
      intro hz
      rw [SimpleGraph.mem_edgeSet] at hz
      rw [trkX2_tupleEdgeFinset, Finset.mem_image]
      rcases hz with ⟨_, t, h | h⟩
      · refine ⟨t, Finset.mem_univ _, ?_⟩
        rw [trkX2_pairEdge, h.1, h.2]
      · refine ⟨t, Finset.mem_univ _, ?_⟩
        rw [trkX2_pairEdge, h.1, h.2]
        exact Sym2.eq_swap
  · intro z hz
    rw [trkX2_tupleEdgeFinset, Finset.mem_image] at hz
    obtain ⟨t, -, rfl⟩ := hz
    rw [trkX2_pairEdge, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact ⟨ne_of_lt (τ t).2, t, Or.inl ⟨rfl, rfl⟩⟩

/-- The deterministic spanning forest of the initial graph of a tuple. -/
noncomputable def trkX2_tupleSpanningForest {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    SimpleGraph (Fin N) :=
  Classical.choose (SimpleGraph.exists_isAcyclic_reachable_eq_le (G := trkX2_tupleGraph τ))

lemma trkX2_tupleSpanningForest_spec {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    trkX2_tupleSpanningForest τ ≤ trkX2_tupleGraph τ ∧
    (trkX2_tupleSpanningForest τ).IsAcyclic ∧
    (trkX2_tupleSpanningForest τ).Reachable = (trkX2_tupleGraph τ).Reachable :=
  Classical.choose_spec (SimpleGraph.exists_isAcyclic_reachable_eq_le (G := trkX2_tupleGraph τ))

lemma trkX2_tupleSpanningForest_le {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    trkX2_tupleSpanningForest τ ≤ trkX2_tupleGraph τ :=
  (trkX2_tupleSpanningForest_spec τ).1

lemma trkX2_tupleSpanningForest_isAcyclic {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    (trkX2_tupleSpanningForest τ).IsAcyclic :=
  (trkX2_tupleSpanningForest_spec τ).2.1

lemma trkX2_tupleSpanningForest_reachable {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    (trkX2_tupleSpanningForest τ).Reachable = (trkX2_tupleGraph τ).Reachable :=
  (trkX2_tupleSpanningForest_spec τ).2.2

lemma trkX2_tupleSpanningForest_support_eq {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    (trkX2_tupleSpanningForest τ).support.toFinset = trkX2_tupleSupport τ := by
  classical
  rw [← trkX2_tupleGraph_support_eq τ]
  apply Finset.ext
  intro v
  rw [Set.mem_toFinset, Set.mem_toFinset]
  constructor
  · intro hv
    rw [SimpleGraph.mem_support] at hv ⊢
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, trkX2_tupleSpanningForest_le τ hw⟩
  · intro hv
    rw [SimpleGraph.mem_support] at hv
    obtain ⟨w, hw⟩ := hv
    have hreach : (trkX2_tupleSpanningForest τ).Reachable v w := by
      rw [trkX2_tupleSpanningForest_reachable τ]
      exact hw.reachable
    exact SimpleGraph.mem_support_of_reachable hw.ne hreach

/-- Leaf-removal encoding of the deterministic spanning forest of a tuple. -/
noncomputable def trkX2_tupleLeafEncoding {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    trkX2_OrientedForest (Fin N) :=
  trkX2_forestLeafEncoding (trkX2_tupleSpanningForest τ)

/-- Number of edges of the deterministic spanning forest of a tuple. -/
noncomputable def trkX2_tupleForestEdges {N k : ℕ} (τ : Fin k → trkX2_Pairs N) : ℕ :=
  (trkX2_tupleLeafEncoding τ).m

lemma trkX2_tupleLeafEncoding_edgeFinset_eq {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    (trkX2_tupleLeafEncoding τ).edgeFinset = (trkX2_tupleSpanningForest τ).edgeFinset :=
  trkX2_forestLeafEncoding_edgeFinset _ (trkX2_tupleSpanningForest_isAcyclic τ)

lemma trkX2_tupleSupport_card_le_two_mul_forestEdges {N k : ℕ}
    (τ : Fin k → trkX2_Pairs N) :
    (trkX2_tupleSupport τ).card ≤ 2 * trkX2_tupleForestEdges τ := by
  let F := trkX2_tupleSpanningForest τ
  let e := trkX2_tupleLeafEncoding τ
  have hsupp : F.support.toFinset = trkX2_tupleSupport τ :=
    trkX2_tupleSpanningForest_support_eq τ
  have hle := trkX2_support_card_le_two_mul_edges F
  have hedge : F.edgeFinset.card = trkX2_tupleForestEdges τ := by
    rw [← trkX2_tupleLeafEncoding_edgeFinset_eq τ]
    exact trkX2_OrientedForest.edgeFinset_card e
  rw [← hsupp, ← hedge]
  exact hle

/-- Crude upper bound on the number of forest edges of a `k`-tuple. -/
lemma trkX2_tupleForestEdges_le {N k : ℕ} (τ : Fin k → trkX2_Pairs N) :
    trkX2_tupleForestEdges τ ≤ (2 * k + 1) ^ 2 := by
  classical
  let F := trkX2_tupleSpanningForest τ
  have hsubFG : F.edgeFinset ⊆ (trkX2_tupleGraph τ).edgeFinset := by
    rw [SimpleGraph.edgeFinset_subset_edgeFinset]
    exact trkX2_tupleSpanningForest_le τ
  have hsup : (trkX2_tupleGraph τ).support ⊆
      (↑(trkX2_tupleSupport τ) : Set (Fin N)) := by
    intro v hv
    have hv' : v ∈ (trkX2_tupleGraph τ).support.toFinset := Set.mem_toFinset.mpr hv
    rw [trkX2_tupleGraph_support_eq τ] at hv'
    exact Finset.mem_coe.mpr hv'
  have hsubsym : (trkX2_tupleGraph τ).edgeFinset ⊆ (trkX2_tupleSupport τ).sym2 := by
    have h := SimpleGraph.edgeFinset_subset_sym2_of_support_subset hsup
    simpa using h
  have hcard : F.edgeFinset.card ≤ ((trkX2_tupleSupport τ).sym2).card :=
    Finset.card_le_card (hsubFG.trans hsubsym)
  have hsym : ((trkX2_tupleSupport τ).sym2).card =
      Nat.choose ((trkX2_tupleSupport τ).card + 1) 2 := Finset.card_sym2 _
  have hv : (trkX2_tupleSupport τ).card ≤ 2 * k := trkX2_tupleSupport_card_le_two_mul τ
  have hbound : Nat.choose ((trkX2_tupleSupport τ).card + 1) 2 ≤ (2 * k + 1) ^ 2 := by
    rw [Nat.choose_two_right]
    have h1 : ((trkX2_tupleSupport τ).card + 1) - 1 = (trkX2_tupleSupport τ).card := by omega
    rw [h1]
    have h2 : ((trkX2_tupleSupport τ).card + 1) * (trkX2_tupleSupport τ).card ≤
        (2 * k + 1) * (2 * k + 1) := by
      apply Nat.mul_le_mul
      · omega
      · omega
    exact (Nat.div_le_self _ 2).trans (by simpa [sq] using h2)
  have hedge : F.edgeFinset.card = trkX2_tupleForestEdges τ := by
    rw [← trkX2_tupleLeafEncoding_edgeFinset_eq τ]
    exact trkX2_OrientedForest.edgeFinset_card (trkX2_tupleLeafEncoding τ)
  calc trkX2_tupleForestEdges τ
      = F.edgeFinset.card := hedge.symm
    _ ≤ ((trkX2_tupleSupport τ).sym2).card := hcard
    _ = Nat.choose ((trkX2_tupleSupport τ).card + 1) 2 := hsym
    _ ≤ (2 * k + 1) ^ 2 := hbound

/-- A product over a mapped finite index set is at most the product over its image when
all factors are at most `1`. -/
lemma trkX2_prod_le_prod_image {ι α : Type*} [Fintype ι] [DecidableEq α]
    (g : ι → α) {w : α → ℝ≥0∞} (hw : ∀ a, w a ≤ 1) :
    (∏ t : ι, w (g t)) ≤ ∏ a ∈ Finset.univ.image g, w a := by
  classical
  let S : Finset α := Finset.univ.image g
  have hmaps : ∀ t ∈ (Finset.univ : Finset ι), g t ∈ S := by
    intro t _
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
    (t := S) hmaps (fun t => w (g t))
  rw [← hfib]
  apply Finset.prod_le_prod
  intro a ha
  have hnonempty : (Finset.univ.filter fun t : ι => g t = a).Nonempty := by
    change a ∈ Finset.univ.image g at ha
    rw [Finset.mem_image] at ha
    obtain ⟨t0, -, ht0⟩ := ha
    exact ⟨t0, by simp [ht0]⟩
  obtain ⟨t0, ht0⟩ := hnonempty
  have hcardpos : 0 < (Finset.univ.filter fun t : ι => g t = a).card :=
    Finset.card_pos.mpr ⟨t0, ht0⟩
  have hrewrite : (∏ t ∈ Finset.univ.filter fun t : ι => g t = a, w (g t))
      = w a ^ (Finset.univ.filter fun t : ι => g t = a).card := by
    apply Finset.prod_eq_pow_card
    intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  rw [hrewrite]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hcardpos)
  rw [hm, pow_succ]
  have hpow : ∀ n : ℕ, w a ^ n ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc w a ^ n * w a ≤ 1 * 1 := mul_le_mul ih (hw a) zero_le zero_le
        _ = 1 := by simp
  calc w a ^ m * w a ≤ 1 * w a := mul_le_mul_of_nonneg_right (hpow m) zero_le
    _ = w a := one_mul _

/-- A product over a superset is at most the product over a subset when all factors are
at most `1`. -/
lemma trkX2_prod_le_prod_subset {α : Type*} [DecidableEq α] {S F : Finset α}
    (hsub : F ⊆ S) {w : α → ℝ≥0∞} (hw : ∀ a, w a ≤ 1) :
    (∏ a ∈ S, w a) ≤ ∏ a ∈ F, w a := by
  classical
  rw [← Finset.prod_sdiff hsub (f := w)]
  have hcomp : (∏ a ∈ S \ F, w a) ≤ 1 := Finset.prod_le_one fun a _ => hw a
  calc (∏ a ∈ S \ F, w a) * (∏ a ∈ F, w a)
      ≤ 1 * (∏ a ∈ F, w a) := mul_le_mul_of_nonneg_right hcomp zero_le
    _ = ∏ a ∈ F, w a := one_mul _

/-- The tuple close-pair weight is dominated by the product along its spanning forest's
leaf-removal encoding. -/
lemma trkX2_prod_tuple_le_forest {N k : ℕ} (τ : Fin k → trkX2_Pairs N)
    (c : ℝ) (X : Fin N → Pos) :
    (∏ t : Fin k, trkX2_wpos c N (X (τ t).1.1) (X (τ t).1.2))
      ≤ ∏ t : Fin (trkX2_tupleLeafEncoding τ).m,
          trkX2_wpos c N (X ((trkX2_tupleLeafEncoding τ).l t))
            (X ((trkX2_tupleLeafEncoding τ).p t)) := by
  classical
  let F := trkX2_tupleSpanningForest τ
  let S : Finset (Sym2 (Fin N)) := trkX2_tupleEdgeFinset τ
  have hstep1 : (∏ t : Fin k, trkX2_wpos c N (X (τ t).1.1) (X (τ t).1.2))
      = ∏ t : Fin k, trkX2_edgeWeight c N X (trkX2_pairEdge (τ t)) := by
    apply Finset.prod_congr rfl
    intro t _
    rw [trkX2_pairEdge, trkX2_edgeWeight_mk]
  have hstep2 : (∏ t : Fin k, trkX2_edgeWeight c N X (trkX2_pairEdge (τ t)))
      ≤ ∏ z ∈ S, trkX2_edgeWeight c N X z := by
    apply trkX2_prod_le_prod_image
    intro z
    exact trkX2_edgeWeight_le_one c N X z
  have hsub : F.edgeFinset ⊆ S := by
    have hFG : F.edgeFinset ⊆ (trkX2_tupleGraph τ).edgeFinset := by
      rw [SimpleGraph.edgeFinset_subset_edgeFinset]
      exact trkX2_tupleSpanningForest_le τ
    have hGeq : (trkX2_tupleGraph τ).edgeFinset = S := trkX2_tupleGraph_edgeFinset_eq τ
    simpa [S, hGeq] using hFG
  have hstep3 : (∏ z ∈ S, trkX2_edgeWeight c N X z)
      ≤ ∏ z ∈ F.edgeFinset, trkX2_edgeWeight c N X z := by
    apply trkX2_prod_le_prod_subset hsub
    intro z
    exact trkX2_edgeWeight_le_one c N X z
  have hstep4 : (∏ t : Fin (trkX2_tupleLeafEncoding τ).m,
        trkX2_wpos c N (X ((trkX2_tupleLeafEncoding τ).l t))
          (X ((trkX2_tupleLeafEncoding τ).p t)))
      = ∏ z ∈ F.edgeFinset, trkX2_edgeWeight c N X z := by
    dsimp [trkX2_tupleLeafEncoding]
    have h := trkX2_prod_leaf_eq_edgeFinset F (trkX2_tupleSpanningForest_isAcyclic τ) c N X
    exact h
  rw [hstep1]
  exact hstep2.trans (hstep3.trans (le_of_eq hstep4.symm))

end VPFPChaos.Tracking.X2
