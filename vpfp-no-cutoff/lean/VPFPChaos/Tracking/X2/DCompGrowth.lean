module

public import VPFPChaos.Tracking.X2.DCompForest

/-!
# X2: existence of a spanning tree on a small connected subset

If a marked vertex has at least `j` vertices in its initial component, then there is a
tree on `j` vertices rooted at the mark, together with a parent function whose edges all
have length at most `R`.  The construction grows the tree one vertex at a time along
edges leaving the current set; in reverse growth order this is a valid leaf-removal
ordering.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The initial edge relation is symmetric. -/
lemma trkX2_edge_symm {R : ℝ} {N : ℕ} {X : Fin N → Pos} {a b : Fin N}
    (h : trkX2_edge R X a b) : trkX2_edge R X b a := by
  exact ⟨h.1.symm, by simpa [trkX2_dist, norm_sub_rev] using h.2⟩

/-- An initial edge gives reachability in the initial graph. -/
lemma trkX2_reach_of_edge {R : ℝ} {N : ℕ} {X : Fin N → Pos} {a b : Fin N}
    (h : trkX2_edge R X a b) : trkX2_reach R X a b :=
  Relation.ReflTransGen.single h

/-- Reachability in the initial graph is transitive. -/
lemma trkX2_reach_trans {R : ℝ} {N : ℕ} {X : Fin N → Pos} {a b c : Fin N}
    (h1 : trkX2_reach R X a b) (h2 : trkX2_reach R X b c) : trkX2_reach R X a c :=
  Relation.ReflTransGen.trans h1 h2

/-- An edge of a reachable vertex remains in the same component. -/
lemma trkX2_edge_of_reach_mem_component {R : ℝ} {N : ℕ} {X : Fin N → Pos} {i a b : Fin N}
    (ha : a ∈ trkX2_component R X i) (h : trkX2_edge R X a b) :
    b ∈ trkX2_component R X i := by
  classical
  rw [trkX2_component, Finset.mem_filter] at ha ⊢
  exact ⟨Finset.mem_univ _, Relation.ReflTransGen.tail ha.2 h⟩

/-- If a reachable endpoint lies outside a finite set, some edge leaves the set. -/
lemma trkX2_exists_edge_out_of_set {R : ℝ} {N : ℕ} {X : Fin N → Pos} {a w : Fin N}
    (h : trkX2_reach R X a w) {S : Finset (Fin N)} (ha : a ∈ S) (hw : w ∉ S) :
    ∃ u ∈ S, ∃ v, v ∉ S ∧ trkX2_edge R X u v := by
  classical
  revert ha
  refine h.head_induction_on
    (motive := fun a' _ => a' ∈ S →
      ∃ u ∈ S, ∃ v, v ∉ S ∧ trkX2_edge R X u v) ?_ ?_
  · intro ha
    exact absurd ha hw
  · intro a' c h' hrest ih ha
    by_cases hc : c ∈ S
    · exact ih hc
    · exact ⟨a', ha, c, hc, h'⟩

/-- A partial rooted tree on `a+1` vertices, with parents at earlier indices. -/
def trkX2_PartialTree (R : ℝ) {N : ℕ} (X : Fin N → Pos) (i : Fin N) (a : ℕ) : Prop :=
  ∃ (v : Fin (a + 1) → Fin N) (q : Fin a → Fin (a + 1)),
    v 0 = i ∧ Function.Injective v ∧
      (∀ t : Fin a, (q t).val < t.val + 1) ∧
      (∀ t : Fin a, trkX2_edge R X (v t.succ) (v (q t))) ∧
      (∀ k : Fin (a + 1), v k ∈ trkX2_component R X i)

/-- The empty partial tree starts from one root. -/
lemma trkX2_partialTree_zero (R : ℝ) {N : ℕ} (X : Fin N → Pos) (i : Fin N)
    (hi : i ∈ trkX2_component R X i) : trkX2_PartialTree R X i 0 := by
  classical
  refine ⟨fun _ => i, fun t => Fin.elim0 t, rfl, ?_, ?_, ?_, ?_⟩
  · intro a b _
    fin_cases a
    fin_cases b
    rfl
  · intro t
    exact Fin.elim0 t
  · intro t
    exact Fin.elim0 t
  · intro k
    fin_cases k
    simpa using hi

/-- Grow a partial tree by one vertex, as long as the component still has room. -/
lemma trkX2_partialTree_succ (R : ℝ) {N : ℕ} {X : Fin N → Pos} {i : Fin N} {a : ℕ}
    (hpt : trkX2_PartialTree R X i a)
    (hroom : a + 1 < (trkX2_component R X i).card) :
    trkX2_PartialTree R X i (a + 1) := by
  classical
  rcases hpt with ⟨v, q, hv0, hvinj, hqlt, hqedge, hvmem⟩
  let S : Finset (Fin N) := Finset.univ.image v
  have hS_card : S.card = a + 1 := by
    rw [Finset.card_image_of_injective _ hvinj]
    simp
  have hSsub : S ⊆ trkX2_component R X i := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨k, -, rfl⟩
    exact hvmem k
  have hproper : ∃ w ∈ trkX2_component R X i, w ∉ S := by
    by_contra h
    push_neg at h
    have hsub : trkX2_component R X i ⊆ S := h
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨w, hwC, hwS⟩ := hproper
  have hiS : i ∈ S := by
    rw [Finset.mem_image]
    exact ⟨0, Finset.mem_univ _, hv0⟩
  have hreach : trkX2_reach R X i w := by
    have := (Finset.mem_filter.mp hwC).2
    exact this
  obtain ⟨u, huS, x, hxS, hux⟩ := trkX2_exists_edge_out_of_set hreach hiS hwS
  rw [Finset.mem_image] at huS
  rcases huS with ⟨s, -, rfl⟩
  have hxC : x ∈ trkX2_component R X i :=
    trkX2_edge_of_reach_mem_component (hvmem s) hux
  -- append `x` at the end of `v`, and record parent `s` for the new vertex
  let v' : Fin (a + 2) → Fin N :=
    Fin.snoc (α := fun _ : Fin (a + 1 + 1) => Fin N) v x
  let q' : Fin (a + 1) → Fin (a + 2) :=
    Fin.snoc (α := fun _ : Fin (a + 1) => Fin (a + 2))
      (fun t : Fin a => (q t).castSucc) (Fin.castSucc s)
  have hv'_cast : ∀ k : Fin (a + 1), v' k.castSucc = v k := fun k =>
    Fin.snoc_castSucc (α := fun _ : Fin (a + 1 + 1) => Fin N) x v k
  have hv'_last : v' (Fin.last (a + 1)) = x :=
    Fin.snoc_last (α := fun _ : Fin (a + 1 + 1) => Fin N) x v
  have hq'_cast : ∀ k : Fin a, q' k.castSucc = (q k).castSucc := fun k =>
    Fin.snoc_castSucc (α := fun _ : Fin (a + 1) => Fin (a + 2))
      (Fin.castSucc s) (fun t : Fin a => (q t).castSucc) k
  have hq'_last : q' (Fin.last a) = Fin.castSucc s :=
    Fin.snoc_last (α := fun _ : Fin (a + 1) => Fin (a + 2))
      (Fin.castSucc s) (fun t : Fin a => (q t).castSucc)
  have hv'0 : v' 0 = i := by
    have h0 : (0 : Fin (a + 2)) = (0 : Fin (a + 1)).castSucc := by ext; simp
    rw [h0]
    exact (hv'_cast 0).trans hv0
  have hv'inj : Function.Injective v' := by
    intro k l hkl
    induction k using Fin.lastCases with
    | last =>
      induction l using Fin.lastCases with
      | last => rfl
      | cast l =>
        exfalso
        have hxw : v' (Fin.last (a + 1)) = x := hv'_last
        have hl : v' l.castSucc = v l := hv'_cast l
        have : x = v l := by rw [← hxw, hkl, hl]
        exact hxS (by
          rw [Finset.mem_image]
          exact ⟨l, Finset.mem_univ _, this.symm⟩)
    | cast k =>
      induction l using Fin.lastCases with
      | last =>
        exfalso
        have hxw : v' (Fin.last (a + 1)) = x := hv'_last
        have hk : v' k.castSucc = v k := hv'_cast k
        have : v k = x := by rw [← hk, hkl, hxw]
        exact hxS (by
          rw [Finset.mem_image]
          exact ⟨k, Finset.mem_univ _, this⟩)
      | cast l =>
        have hk : v' k.castSucc = v k := hv'_cast k
        have hl : v' l.castSucc = v l := hv'_cast l
        rw [hk, hl] at hkl
        have := hvinj hkl
        simp [this]
  have hq'lt : ∀ t : Fin (a + 1), (q' t).val < t.val + 1 := by
    intro t
    induction t using Fin.lastCases with
    | last =>
      simp only [q', Fin.snoc_last]
      have hs : s.val < a + 1 := s.isLt
      simpa using hs
    | cast t =>
      have hq := hqlt t
      simp only [q', Fin.snoc_castSucc]
      have : ((q t).castSucc).val = (q t).val := rfl
      rw [this]
      simpa using hq
  have hq'edge : ∀ t : Fin (a + 1), trkX2_edge R X (v' t.succ) (v' (q' t)) := by
    intro t
    induction t using Fin.lastCases with
    | last =>
      -- new edge x -- u
      have hchild : (Fin.last a).succ = (Fin.last (a + 1) : Fin (a + 2)) := by
        simpa using Fin.succ_last a
      have hval : v' (Fin.last a).succ = x := by
        rw [hchild]
        exact hv'_last
      have hq : q' (Fin.last a) = s.castSucc := hq'_last
      have hpar : v' (q' (Fin.last a)) = v s := by
        rw [hq]
        exact hv'_cast s
      rw [hval, hpar]
      exact trkX2_edge_symm hux
    | cast t =>
      have hchild : t.castSucc.succ = (t.succ).castSucc := Fin.succ_castSucc t
      have hval : v' t.castSucc.succ = v t.succ := by
        rw [hchild]
        exact hv'_cast t.succ
      have hq : q' t.castSucc = (q t).castSucc := hq'_cast t
      have hpar : v' (q' t.castSucc) = v (q t) := by
        rw [hq]
        exact hv'_cast (q t)
      rw [hval, hpar]
      exact hqedge t
  have hv'mem : ∀ k : Fin (a + 2), v' k ∈ trkX2_component R X i := by
    intro k
    induction k using Fin.lastCases with
    | last =>
      have : v' (Fin.last (a + 1)) = x := hv'_last
      rw [this]
      exact hxC
    | cast k =>
      have : v' k.castSucc = v k := hv'_cast k
      rw [this]
      exact hvmem k
  exact ⟨v', q', hv'0, hv'inj, hq'lt, hq'edge, hv'mem⟩

/-- Iterating the growth step. -/
lemma trkX2_partialTree_exists (R : ℝ) {N : ℕ} (X : Fin N → Pos) (i : Fin N) :
    ∀ m : ℕ, m + 1 ≤ (trkX2_component R X i).card →
      ∃ v : Fin (m + 1) → Fin N, ∃ q : Fin m → Fin (m + 1),
        v 0 = i ∧ Function.Injective v ∧
          (∀ t : Fin m, (q t).val < t.val + 1) ∧
          (∀ t : Fin m, trkX2_edge R X (v t.succ) (v (q t))) ∧
          (∀ k : Fin (m + 1), v k ∈ trkX2_component R X i) := by
  intro m
  induction m with
  | zero =>
      intro hm
      have hi : i ∈ trkX2_component R X i := by
        classical
        rw [trkX2_component, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      obtain ⟨v, q, hv0, hvinj, hqlt, hqedge, hvmem⟩ :=
        trkX2_partialTree_zero R X i hi
      exact ⟨v, q, hv0, hvinj, hqlt, hqedge, hvmem⟩
  | succ m ih =>
      intro hm
      have hm' : m + 1 ≤ (trkX2_component R X i).card := by omega
      obtain ⟨v, q, hv0, hvinj, hqlt, hqedge, hvmem⟩ := ih hm'
      have hpt : trkX2_PartialTree R X i m :=
        ⟨v, q, hv0, hvinj, hqlt, hqedge, hvmem⟩
      have hroom : m + 1 < (trkX2_component R X i).card := by omega
      obtain ⟨v', q', hv'0, hv'inj, hq'lt, hq'edge, hv'mem⟩ :=
        trkX2_partialTree_succ R hpt hroom
      exact ⟨v', q', hv'0, hv'inj, hq'lt, hq'edge, hv'mem⟩

end VPFPChaos.Tracking.X2
