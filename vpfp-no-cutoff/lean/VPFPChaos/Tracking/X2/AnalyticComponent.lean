module

public import VPFPChaos.Tracking.Interface.X2
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.Algebra.Order.Field

/-!
# X2: measurability of the initial component map

This file proves that reachability in the initial graph is measurable as a
predicate of the initial configuration, hence the component map
`X ↦ trkX2_component R X i` is measurable.  The key observation is that
reachability is the intersection of all edge-closed finsets containing the
starting vertex, a finite measurable condition.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

/-- Reachability is characterized by all edge-closed finsets containing `i`. -/
lemma trkX2_reach_iff_closed {N : ℕ} (R : ℝ) (X : Fin N → Pos) (i j : Fin N) :
    trkX2_reach R X i j ↔
      ∀ S : Finset (Fin N), i ∈ S →
        (∀ a ∈ S, ∀ b : Fin N, trkX2_edge R X a b → b ∈ S) → j ∈ S := by
  constructor
  · intro hreach S hi hclosed
    induction hreach with
    | refl => exact hi
    | tail _ hbc ih => exact hclosed _ ih _ hbc
  · intro h
    have hi : i ∈ trkX2_component R X i := by
      classical
      unfold trkX2_component trkX2_reach
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.ReflTransGen.refl
    have hclosed : ∀ a ∈ trkX2_component R X i, ∀ b : Fin N,
        trkX2_edge R X a b → b ∈ trkX2_component R X i := by
      intro a ha b hab
      have hra : trkX2_reach R X i a := by
        classical
        simpa [trkX2_component] using ha
      have hrb : trkX2_reach R X i b := Relation.ReflTransGen.tail hra hab
      classical
      simpa [trkX2_component] using hrb
    have hmem := h (trkX2_component R X i) hi hclosed
    classical
    simpa [trkX2_component] using hmem

/-- Measurability of the distance `X ↦ ‖X a - X b‖`. -/
lemma trkX2_measurable_dist {N : ℕ} (a b : Fin N) :
    Measurable fun X : Fin N → Pos => trkX2_dist X a b := by
  unfold trkX2_dist
  have ha : Continuous fun X : Fin N → Pos => X a := continuous_apply a
  have hb : Continuous fun X : Fin N → Pos => X b := continuous_apply b
  exact ((ha.sub hb).norm).measurable

/-- The set of configurations where an edge implies membership in `S` is measurable. -/
lemma trkX2_measurableSet_edge_imp {N : ℕ} (R : ℝ) (a b : Fin N) (S : Finset (Fin N)) :
    MeasurableSet {X : Fin N → Pos | trkX2_edge R X a b → b ∈ S} := by
  by_cases hb : b ∈ S
  · have hset : {X : Fin N → Pos | trkX2_edge R X a b → b ∈ S} = univ := by
      ext X; simp [hb]
    rw [hset]; exact MeasurableSet.univ
  · by_cases hab : a = b
    · subst hab
      have hset : {X : Fin N → Pos | trkX2_edge R X a a → a ∈ S} = univ := by
        ext X; simp [trkX2_edge, hb]
      rw [hset]; exact MeasurableSet.univ
    · have hset : {X : Fin N → Pos | trkX2_edge R X a b → b ∈ S} =
          {X : Fin N → Pos | ¬ (trkX2_dist X a b ≤ R)} := by
        ext X
        simp [trkX2_edge, hb, hab]
      rw [hset]
      exact (measurableSet_le (trkX2_measurable_dist a b) measurable_const).compl

/-- The set of configurations where `S` is closed under the initial graph edges is measurable. -/
lemma trkX2_measurableSet_closed {N : ℕ} (R : ℝ) (S : Finset (Fin N)) :
    MeasurableSet {X : Fin N → Pos |
      ∀ a ∈ S, ∀ b : Fin N, trkX2_edge R X a b → b ∈ S} := by
  have hset : {X : Fin N → Pos | ∀ a ∈ S, ∀ b : Fin N, trkX2_edge R X a b → b ∈ S} =
      ⋂ a : S, ⋂ b : Fin N, {X : Fin N → Pos | trkX2_edge R X a.1 b → b ∈ S} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h a b; exact h a.1 a.2 b
    · intro h a ha b; exact h ⟨a, ha⟩ b
  rw [hset]
  exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b =>
    trkX2_measurableSet_edge_imp R a.1 b S

/-- Reachability in the initial graph is a measurable event. -/
lemma trkX2_measurableSet_reach {N : ℕ} (R : ℝ) (i j : Fin N) :
    MeasurableSet {X : Fin N → Pos | trkX2_reach R X i j} := by
  have hset : {X : Fin N → Pos | trkX2_reach R X i j} =
      ⋂ S : Finset (Fin N), {X : Fin N → Pos |
        i ∉ S ∨ ¬ (∀ a ∈ S, ∀ b : Fin N, trkX2_edge R X a b → b ∈ S) ∨ j ∈ S} := by
    ext X
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [trkX2_reach_iff_closed]
    constructor
    · intro h S
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · exact Or.inr (Or.inr hj)
        · exact Or.inr (Or.inl fun hclosed => hj (h S hi hclosed))
      · exact Or.inl hi
    · intro h S hi hclosed
      rcases h S with h1 | h2 | h3
      · exact absurd hi h1
      · exact absurd hclosed h2
      · exact h3
  rw [hset]
  refine MeasurableSet.iInter fun S => ?_
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · have hconst : {X : Fin N → Pos |
          i ∉ S ∨ ¬ (∀ a ∈ S, ∀ b : Fin N, trkX2_edge R X a b → b ∈ S) ∨ j ∈ S} = univ := by
        ext X; simp [hi, hj]
      rw [hconst]; exact MeasurableSet.univ
    · have heq : {X : Fin N → Pos |
          i ∉ S ∨ ¬ (∀ a ∈ S, ∀ b : Fin N, trkX2_edge R X a b → b ∈ S) ∨ j ∈ S} =
          {X : Fin N → Pos | ¬ (∀ a ∈ S, ∀ b : Fin N, trkX2_edge R X a b → b ∈ S)} := by
        ext X; simp [hi, hj]
      rw [heq]
      exact (trkX2_measurableSet_closed R S).compl
  · have hconst : {X : Fin N → Pos |
        i ∉ S ∨ ¬ (∀ a ∈ S, ∀ b : Fin N, trkX2_edge R X a b → b ∈ S) ∨ j ∈ S} = univ := by
      ext X; simp [hi]
    rw [hconst]; exact MeasurableSet.univ

/-- The component map `X ↦ component of i` is measurable. -/
lemma trkX2_measurable_component {N : ℕ} (R : ℝ) (i : Fin N) :
    Measurable fun X : Fin N → Pos => trkX2_component R X i := by
  rw [measurable_finset_iff_measurable_set]
  refine measurable_set_iff.mpr fun j => ?_
  refine measurableSet_setOfPred.mp ?_
  have hset : {X : Fin N → Pos | j ∈ (trkX2_component R X i : Set (Fin N))} =
      {X : Fin N → Pos | trkX2_reach R X i j} := by
    ext X
    classical
    simp [trkX2_component]
  rw [hset]
  exact trkX2_measurableSet_reach R i j

end VPFPChaos.Tracking.X2
