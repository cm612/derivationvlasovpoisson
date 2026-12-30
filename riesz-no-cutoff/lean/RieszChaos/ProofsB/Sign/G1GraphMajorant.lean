module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Weighted graph majorants for external derivatives (G1)

TeX 1733–1756: derivatives of a predicted path with respect to external
initial marks are bounded by finite sums of products of the three link
weights `H`, `H'/D`, `D H` along connected graphs joining the path label to
all external differentiation labels, intermediate labels summed over.

This module formalises the combinatorial calculus of such "weighted graph
majorants".  A `BTree ι w r` is a rooted tree with vertex labels in `ι` and
edge weights `w : ι → ι → ℝ`.  `GraphMajorizes w r S f` means that `f` is
dominated by a finite sum of weighted rooted trees, each covering the
external label set `S`.

The main results are:

* `GraphMajorizes.add`, `mul`, `const_mul`: closure under sums and products
  (a product glues two rooted trees at the root with `BTree.fork`);
* `GraphMajorizes.attach`, `GraphMajorizes.branchSum`: attaching a new
  external label or summing over an intermediate label;
* `GraphMajorizes.rowSum_le`: the row-sum pruning estimate;
* `GraphMajorizes.step`: one chain-rule update step preserves the class
  (the concrete first induction step of G1).
-/

@[expose] public section

open Finset BigOperators

set_option linter.unusedSectionVars false

universe u

namespace RieszChaos.ProofsB.G

/-! ## Rooted labelled trees -/

/-- A rooted tree with labels in `ι` and edge weights `w`.
`leaf r` is the single vertex `r`; `child t` joins a new root `r` to the
root `p` of `t` by the edge weight `w r p`; `fork` unions two trees with
the same root. -/
inductive BTree (ι : Type u) (w : ι → ι → ℝ) : ι → Type u
  | leaf (r : ι) : BTree ι w r
  | child {r p : ι} : BTree ι w p → BTree ι w r
  | fork {r : ι} : BTree ι w r → BTree ι w r → BTree ι w r

/-- Weight of a rooted tree: the product of the edge weights. -/
noncomputable def BTree.eval {ι : Type u} {w : ι → ι → ℝ} :
    {r : ι} → BTree ι w r → ℝ
  | _, .leaf _ => 1
  | r, .child (p := p) t => w r p * BTree.eval t
  | _, .fork t₁ t₂ => BTree.eval t₁ * BTree.eval t₂

@[simp] lemma BTree.eval_leaf {ι : Type u} {w : ι → ι → ℝ} (r : ι) :
    (BTree.leaf (w := w) r).eval = 1 := rfl

@[simp] lemma BTree.eval_child {ι : Type u} {w : ι → ι → ℝ} {r p : ι}
    (t : BTree ι w p) :
    (BTree.child (w := w) (r := r) t).eval = w r p * t.eval := rfl

@[simp] lemma BTree.eval_fork {ι : Type u} {w : ι → ι → ℝ} {r : ι}
    (t₁ t₂ : BTree ι w r) :
    (BTree.fork t₁ t₂).eval = t₁.eval * t₂.eval := rfl

lemma BTree.eval_nonneg {ι : Type u} {w : ι → ι → ℝ} (hw : ∀ a b, 0 ≤ w a b) :
    {r : ι} → (t : BTree ι w r) → 0 ≤ t.eval
  | _, .leaf _ => zero_le_one
  | r, .child (p := p) t => mul_nonneg (hw r p) (BTree.eval_nonneg hw t)
  | _, .fork t₁ t₂ => mul_nonneg (BTree.eval_nonneg hw t₁) (BTree.eval_nonneg hw t₂)

/-- Set of vertex labels appearing in a rooted tree. -/
noncomputable def BTree.vertices {ι : Type u} [DecidableEq ι] {w : ι → ι → ℝ} :
    {r : ι} → BTree ι w r → Finset ι
  | r, .leaf _ => {r}
  | r, .child (p := _) t => insert r (BTree.vertices t)
  | _, .fork t₁ t₂ => BTree.vertices t₁ ∪ BTree.vertices t₂

@[simp] lemma BTree.vertices_leaf {ι : Type u} [DecidableEq ι] {w : ι → ι → ℝ}
    (r : ι) : (BTree.leaf (w := w) r).vertices = {r} := rfl

@[simp] lemma BTree.vertices_child {ι : Type u} [DecidableEq ι] {w : ι → ι → ℝ}
    {r p : ι} (t : BTree ι w p) :
    (BTree.child (w := w) (r := r) t).vertices = insert r t.vertices := rfl

@[simp] lemma BTree.vertices_fork {ι : Type u} [DecidableEq ι] {w : ι → ι → ℝ}
    {r : ι} (t₁ t₂ : BTree ι w r) :
    (BTree.fork t₁ t₂).vertices = t₁.vertices ∪ t₂.vertices := rfl

lemma BTree.root_mem_vertices {ι : Type u} [DecidableEq ι] {w : ι → ι → ℝ} :
    {r : ι} → (t : BTree ι w r) → r ∈ t.vertices
  | r, .leaf _ => by simp
  | r, .child (p := _) t => by simp
  | r, .fork t₁ t₂ => by
      simp only [BTree.vertices_fork, mem_union]
      exact Or.inl (BTree.root_mem_vertices t₁)

/-! ## Weighted tree terms -/

/-- A tree term: a rooted tree together with a nonnegative coefficient. -/
structure TreeTerm (ι : Type u) (w : ι → ι → ℝ) (r : ι) where
  tree : BTree ι w r
  coeff : ℝ
  coeff_nonneg : 0 ≤ coeff

/-- Value of a tree term: coefficient times the edge-weight product. -/
noncomputable def TreeTerm.value {ι : Type u} {w : ι → ι → ℝ} {r : ι}
    (t : TreeTerm ι w r) : ℝ :=
  t.coeff * t.tree.eval

lemma TreeTerm.value_nonneg {ι : Type u} {w : ι → ι → ℝ} (hw : ∀ a b, 0 ≤ w a b)
    {r : ι} (t : TreeTerm ι w r) : 0 ≤ t.value :=
  mul_nonneg t.coeff_nonneg (BTree.eval_nonneg hw t.tree)

/-- Scale a tree term by a nonnegative constant. -/
def TreeTerm.scale {ι : Type u} {w : ι → ι → ℝ} {r : ι} (c : ℝ) (hc : 0 ≤ c)
    (t : TreeTerm ι w r) : TreeTerm ι w r :=
  ⟨t.tree, c * t.coeff, mul_nonneg hc t.coeff_nonneg⟩

/-- Attach a new root `r` above a tree term rooted at `p`. -/
def TreeTerm.child {ι : Type u} {w : ι → ι → ℝ} {r p : ι}
    (t : TreeTerm ι w p) : TreeTerm ι w r :=
  ⟨BTree.child t.tree, t.coeff, t.coeff_nonneg⟩

/-- Glue two tree terms at their common root. -/
def TreeTerm.fork {ι : Type u} {w : ι → ι → ℝ} {r : ι}
    (t₁ t₂ : TreeTerm ι w r) : TreeTerm ι w r :=
  ⟨BTree.fork t₁.tree t₂.tree, t₁.coeff * t₂.coeff,
    mul_nonneg t₁.coeff_nonneg t₂.coeff_nonneg⟩

@[simp] lemma TreeTerm.value_scale {ι : Type u} {w : ι → ι → ℝ} {r : ι}
    (c : ℝ) (hc : 0 ≤ c) (t : TreeTerm ι w r) :
    (t.scale c hc).value = c * t.value := by
  simp only [TreeTerm.value, TreeTerm.scale]
  ring

@[simp] lemma TreeTerm.value_child {ι : Type u} {w : ι → ι → ℝ} {r p : ι}
    (t : TreeTerm ι w p) :
    (t.child (r := r)).value = w r p * t.value := by
  simp only [TreeTerm.value, TreeTerm.child, BTree.eval_child]
  ring

@[simp] lemma TreeTerm.value_fork {ι : Type u} {w : ι → ι → ℝ} {r : ι}
    (t₁ t₂ : TreeTerm ι w r) :
    (t₁.fork t₂).value = t₁.value * t₂.value := by
  simp only [TreeTerm.value, TreeTerm.fork, BTree.eval_fork]
  ring

/-! ## Graph majorants -/

/-- `GraphMajorizes w r S f` holds if `f` is dominated by a finite sum of
tree terms rooted at `r`, every tree covering the external label set `S`. -/
def GraphMajorizes (ι : Type u) [DecidableEq ι] (w : ι → ι → ℝ) (r : ι)
    (S : Finset ι) (f : ℝ) : Prop :=
  ∃ (κ : Type u) (s : Finset κ) (terms : κ → TreeTerm ι w r),
    (∀ i ∈ s, S ⊆ (terms i).tree.vertices) ∧
      f ≤ ∑ i ∈ s, (terms i).value

namespace GraphMajorizes

variable {ι : Type u} [DecidableEq ι] {w : ι → ι → ℝ}

lemma mono {r : ι} {S : Finset ι} {f g : ℝ} (hfg : f ≤ g)
    (hg : GraphMajorizes ι w r S g) : GraphMajorizes ι w r S f := by
  obtain ⟨κ, s, terms, hcov, hle⟩ := hg
  exact ⟨κ, s, terms, hcov, le_trans hfg hle⟩

lemma weaken {r : ι} {S T : Finset ι} {f : ℝ} (hST : S ⊆ T)
    (h : GraphMajorizes ι w r T f) : GraphMajorizes ι w r S f := by
  obtain ⟨κ, s, terms, hcov, hle⟩ := h
  exact ⟨κ, s, terms, fun i hi => Subset.trans hST (hcov i hi), hle⟩

lemma congr {r : ι} {S T : Finset ι} {f : ℝ} (hST : S = T)
    (h : GraphMajorizes ι w r S f) : GraphMajorizes ι w r T f := by
  subst hST
  exact h

lemma zero {r : ι} {S : Finset ι} {f : ℝ} (hf : f ≤ 0) :
    GraphMajorizes ι w r S f := by
  refine ⟨ULift.{u} PEmpty, ∅, fun i => PEmpty.elim i.down, ?_, ?_⟩
  · intro i hi
    simp at hi
  · simpa using hf

lemma base {r : ι} : GraphMajorizes ι w r ∅ (1 : ℝ) := by
  refine ⟨ULift.{u} Unit, {ULift.up ()},
    fun _ => ⟨BTree.leaf (w := w) r, 1, zero_le_one⟩, ?_, ?_⟩
  · intro i hi
    simp
  · simp [TreeTerm.value]

lemma add {r : ι} {S : Finset ι} {f₁ f₂ : ℝ}
    (h₁ : GraphMajorizes ι w r S f₁) (h₂ : GraphMajorizes ι w r S f₂) :
    GraphMajorizes ι w r S (f₁ + f₂) := by
  obtain ⟨κ₁, s₁, t₁, hc₁, hl₁⟩ := h₁
  obtain ⟨κ₂, s₂, t₂, hc₂, hl₂⟩ := h₂
  refine ⟨κ₁ ⊕ κ₂, s₁.disjSum s₂, Sum.elim t₁ t₂, ?_, ?_⟩
  · intro i hi
    rcases mem_disjSum.mp hi with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hc₁ a ha
    · exact hc₂ b hb
  · rw [Finset.sum_disjSum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    linarith

lemma const_mul {r : ι} {S : Finset ι} {f c : ℝ} (hc : 0 ≤ c)
    (h : GraphMajorizes ι w r S f) :
    GraphMajorizes ι w r S (c * f) := by
  obtain ⟨κ, s, t, hcov, hle⟩ := h
  refine ⟨κ, s, fun i => (t i).scale c hc, ?_, ?_⟩
  · intro i hi
    simpa [TreeTerm.scale, BTree.vertices] using hcov i hi
  · have hsum : ∑ i ∈ s, ((t i).scale c hc).value = c * ∑ i ∈ s, (t i).value := by
      simp [Finset.mul_sum]
    rw [hsum]
    exact mul_le_mul_of_nonneg_left hle hc

lemma mul (hw : ∀ a b, 0 ≤ w a b) {r : ι} {S T : Finset ι} {f g : ℝ}
    (_hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hf : GraphMajorizes ι w r S f) (hg : GraphMajorizes ι w r T g) :
    GraphMajorizes ι w r (S ∪ T) (f * g) := by
  obtain ⟨κ₁, s₁, t₁, hc₁, hl₁⟩ := hf
  obtain ⟨κ₂, s₂, t₂, hc₂, hl₂⟩ := hg
  have hS1 : 0 ≤ ∑ i ∈ s₁, (t₁ i).value :=
    Finset.sum_nonneg fun i _ => TreeTerm.value_nonneg hw (t₁ i)
  refine ⟨κ₁ × κ₂, s₁ ×ˢ s₂, fun p => (t₁ p.1).fork (t₂ p.2), ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_product] at hp
    intro x hx
    rw [Finset.mem_union] at hx
    simp only [TreeTerm.fork, BTree.vertices_fork, Finset.mem_union]
    rcases hx with hx | hx
    · exact Or.inl (hc₁ p.1 hp.1 hx)
    · exact Or.inr (hc₂ p.2 hp.2 hx)
  · have hsum : ∑ p ∈ s₁ ×ˢ s₂, ((t₁ p.1).fork (t₂ p.2)).value =
        (∑ i ∈ s₁, (t₁ i).value) * (∑ j ∈ s₂, (t₂ j).value) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
      simp [TreeTerm.value_fork]
    rw [hsum]
    exact mul_le_mul hl₁ hl₂ hg0 hS1

lemma attach (hw : ∀ a b, 0 ≤ w a b) {r p : ι} {S : Finset ι} {f : ℝ}
    (h : GraphMajorizes ι w p S f) :
    GraphMajorizes ι w r (insert p S) (w r p * f) := by
  obtain ⟨κ, s, t, hcov, hle⟩ := h
  refine ⟨κ, s, fun i => (t i).child (r := r), ?_, ?_⟩
  · intro i hi x hx
    change x ∈ (BTree.child (t i).tree).vertices
    rw [BTree.vertices_child, Finset.mem_insert]
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxS
    · exact Or.inr (BTree.root_mem_vertices (t i).tree)
    · exact Or.inr (hcov i hi hxS)
  · have hsum : ∑ i ∈ s, ((t i).child (r := r)).value =
        w r p * ∑ i ∈ s, (t i).value := by
      simp [Finset.mul_sum]
    rw [hsum]
    exact mul_le_mul_of_nonneg_left hle (hw r p)

lemma sum_finset (_hw : ∀ a b, 0 ≤ w a b) {r : ι} {S : Finset ι}
    {A : Type u} [DecidableEq A] (σ : Finset A) {g : A → ℝ}
    (hg : ∀ a ∈ σ, GraphMajorizes ι w r S (g a)) :
    GraphMajorizes ι w r S (∑ a ∈ σ, g a) := by
  classical
  have hex : ∀ a : A, ∃ (κ : Type u) (s : Finset κ) (t : κ → TreeTerm ι w r),
      (∀ i ∈ s, S ⊆ (t i).tree.vertices) ∧
        (a ∈ σ → g a ≤ ∑ i ∈ s, (t i).value) := by
    intro a
    by_cases ha : a ∈ σ
    · obtain ⟨κ, s, t, hcov, hle⟩ := hg a ha
      exact ⟨κ, s, t, hcov, fun _ => hle⟩
    · exact ⟨ULift.{u} PEmpty, ∅, fun i => PEmpty.elim i.down,
        fun i hi => absurd hi (Finset.notMem_empty i), fun h => absurd h ha⟩
  choose κ s t hcov hle using hex
  refine ⟨Sigma κ, σ.sigma s, fun x => t x.1 x.2, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.mp hx
    exact hcov x.1 x.2 hx2
  · have hsum : ∑ x ∈ σ.sigma s, (t x.1 x.2).value =
        ∑ a ∈ σ, ∑ i ∈ s a, (t a i).value :=
      (Finset.sum_sigma' σ s (fun a i => (t a i).value)).symm
    rw [hsum]
    exact Finset.sum_le_sum fun a ha => hle a ha

lemma branchSum [Fintype ι] (hw : ∀ a b, 0 ≤ w a b) {r : ι} {S : Finset ι}
    {f : ι → ℝ} (hf : ∀ p, GraphMajorizes ι w p S (f p)) :
    GraphMajorizes ι w r S (∑ p : ι, w r p * f p) := by
  classical
  have hex : ∀ p : ι, ∃ (κ : Type u) (s : Finset κ) (t : κ → TreeTerm ι w p),
      (∀ i ∈ s, S ⊆ (t i).tree.vertices) ∧ f p ≤ ∑ i ∈ s, (t i).value :=
    fun p => hf p
  choose κ s t hcov hle using hex
  refine ⟨Sigma κ, Finset.univ.sigma s, fun x => (t x.1 x.2).child (r := r), ?_, ?_⟩
  · intro x hx
    obtain ⟨_, hx2⟩ := Finset.mem_sigma.mp hx
    have h := hcov x.1 x.2 hx2
    intro y hy
    exact Finset.mem_insert_of_mem (h hy)
  · have hsigma : ∑ p : ι, ∑ i ∈ s p, ((t p i).child (r := r)).value =
        ∑ x ∈ Finset.univ.sigma s, ((t x.1 x.2).child (r := r)).value :=
      Finset.sum_sigma' Finset.univ s
        (fun p i => ((t p i).child (r := r)).value)
    have hsum : ∑ x ∈ Finset.univ.sigma s,
        ((t x.1 x.2).child (r := r)).value =
        ∑ p : ι, w r p * ∑ i ∈ s p, (t p i).value := by
      rw [← hsigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [TreeTerm.value_child, Finset.mul_sum]
    rw [hsum]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hle p) (hw r p)

lemma merge (hw : ∀ a b, 0 ≤ w a b) {k p : ι} {S₁ S₂ : Finset ι} {f g : ℝ}
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hp : GraphMajorizes ι w p S₁ f) (hk : GraphMajorizes ι w k S₂ g) :
    GraphMajorizes ι w k (S₁ ∪ S₂) (w k p * f * g) := by
  have h1 : GraphMajorizes ι w k (insert p S₁) (w k p * f) := attach hw hp
  have h2 : GraphMajorizes ι w k (insert p S₁ ∪ S₂) ((w k p * f) * g) :=
    mul hw (mul_nonneg (hw k p) hf0) hg0 h1 hk
  have hsub : S₁ ∪ S₂ ⊆ insert p S₁ ∪ S₂ := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  have h3 := weaken hsub h2
  simpa [mul_assoc] using h3

/-- Row-sum pruning estimate: if all entries of a family are bounded by a
common `C`, summing against a weight row costs the row sum times `C`. -/
lemma rowSum_le [Fintype ι] (hw : ∀ a b, 0 ≤ w a b) {r : ι} {f : ι → ℝ} {C : ℝ}
    (hf : ∀ p, f p ≤ C) :
    ∑ p : ι, w r p * f p ≤ (∑ p : ι, w r p) * C := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hf p) (hw r p)

lemma rowSum_le_of_le [Fintype ι] (hw : ∀ a b, 0 ≤ w a b) {r : ι} {f : ι → ℝ}
    {C δ : ℝ} (hC : 0 ≤ C) (hf : ∀ p, f p ≤ C)
    (hδ : ∑ p : ι, w r p ≤ δ) :
    ∑ p : ι, w r p * f p ≤ δ * C :=
  le_trans (rowSum_le hw hf) (mul_le_mul_of_nonneg_right hδ hC)


lemma treeTerm {r : ι} (t : TreeTerm ι w r) {S : Finset ι}
    (hS : S ⊆ t.tree.vertices) :
    GraphMajorizes ι w r S t.value := by
  refine ⟨ULift.{u} Unit, {ULift.up ()}, fun _ => t, ?_, ?_⟩
  · intro i _
    exact hS
  · simp

/-- Concrete intermediate-label summation: a three-edge path
`k → p → l → s` with both intermediate labels summed over is still a graph
majorant for root `k` and the single external label `s`. -/
lemma walk3 [Fintype ι] (hw : ∀ a b, 0 ≤ w a b) (k s : ι) :
    GraphMajorizes ι w k {s} (∑ p : ι, ∑ l : ι, w k p * w p l * w l s) := by
  have hterm : ∀ q ∈ (Finset.univ : Finset (ι × ι)),
      GraphMajorizes ι w k {s} (w k q.1 * w q.1 q.2 * w q.2 s) := by
    intro q _
    have hbase : GraphMajorizes ι w s ∅ (1 : ℝ) := GraphMajorizes.base
    have h1 : GraphMajorizes ι w q.2 {s} (w q.2 s * 1) := by
      have h := GraphMajorizes.attach (w := w) (r := q.2) (p := s) (S := ∅) hw hbase
      simpa using h
    have h1' : GraphMajorizes ι w q.2 {s} (w q.2 s) := by simpa using h1
    have h2 : GraphMajorizes ι w q.1 (insert q.2 {s}) (w q.1 q.2 * w q.2 s) :=
      GraphMajorizes.attach hw h1'
    have h3 : GraphMajorizes ι w k (insert q.1 (insert q.2 {s}))
        (w k q.1 * (w q.1 q.2 * w q.2 s)) :=
      GraphMajorizes.attach hw h2
    have hsub : ({s} : Finset ι) ⊆ insert q.1 (insert q.2 {s}) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      exact Or.inr (Or.inr hx)
    have h4 := GraphMajorizes.weaken hsub h3
    convert h4 using 1
    ring
  have h := GraphMajorizes.sum_finset hw (Finset.univ : Finset (ι × ι)) hterm
  have h2 : (∑ p : ι, ∑ l : ι, w k p * w p l * w l s) =
      ∑ q ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι),
        w k q.1 * w q.1 q.2 * w q.2 s := by
    rw [Finset.sum_product]
  rw [h2, Finset.univ_product_univ]
  exact h


/-- Restricted intermediate-label summation over an arbitrary finite set of
neighbour labels (used by the `predictionOmitIndex` sums of `eq:good`). -/
lemma branchSum_finset [Fintype ι] (hw : ∀ a b, 0 ≤ w a b) {r : ι} {S : Finset ι}
    (σ : Finset ι) {f : ι → ℝ} (hf : ∀ p, GraphMajorizes ι w p S (f p)) :
    GraphMajorizes ι w r S (∑ p ∈ σ, w r p * f p) := by
  refine sum_finset hw σ (g := fun p => w r p * f p) ?_
  intro p _
  have h1 : GraphMajorizes ι w r (insert p S) (w r p * f p) := attach hw (hf p)
  exact weaken (Finset.subset_insert p S) h1

end GraphMajorizes

end RieszChaos.ProofsB.G
