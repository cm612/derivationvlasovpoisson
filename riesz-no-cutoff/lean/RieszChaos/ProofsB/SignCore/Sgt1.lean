module

public import RieszChaos.ProofsB.SignCore.SgwDefs
public import RieszChaos.ProofsB.SignCore.Sgt1A

/-! # T1. A finite forest with prescribed roots, as a parent function (prefix `sgt1`). -/

@[expose] public section
open scoped Classical
namespace RieszChaos.ProofsB

/-- T1. A finite forest with prescribed roots `ρ`, as a parent function. -/
theorem sgt_root {V : Type} [Fintype V] [DecidableEq V] (T : Finset (Sym2 V))
    (hd : ∀ e ∈ T, ¬ e.IsDiag)
    (ha : (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).IsAcyclic) (ρ : V → V)
    (hρ : ∀ v, SgwJoin T v (ρ v)) (hρ' : ∀ v w, SgwJoin T v w → ρ v = ρ w) :
    ∃ (parent : V → V) (depth : V → ℕ), (∀ v, depth v = 0 ↔ v = ρ v) ∧
      (∀ v, 0 < depth v → s(v, parent v) ∈ T ∧ depth (parent v) < depth v) ∧
      (∀ e ∈ T, ∃ v, 0 < depth v ∧ s(v, parent v) = e) ∧
      (∀ v w, 0 < depth v → 0 < depth w → s(v, parent v) = s(w, parent w) → v = w) ∧
      ∀ v, depth v ≤ T.card := by
  set G := SimpleGraph.fromEdgeSet (T : Set (Sym2 V)) with hGdef
  have hr : ∀ v, G.Reachable v (ρ v) := fun v => hρ v
  have hadjT : ∀ a b, G.Adj a b → s(a, b) ∈ T := fun a b h =>
    Finset.mem_coe.1 ((SimpleGraph.fromEdgeSet_adj _).1 h).1
  have hstep : ∀ v, ∃ w, 0 < G.dist v (ρ v) → G.Adj v w ∧ G.dist w (ρ v) + 1 = G.dist v (ρ v) := by
    intro v
    by_cases h : 0 < G.dist v (ρ v)
    · have hne : v ≠ ρ v := fun h' => by
        have := (hr v).dist_eq_zero_iff.2 h'
        omega
      obtain ⟨w, h1, h2⟩ := sgt1_step (hr v) hne
      exact ⟨w, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose parent hpar using hstep
  have hdec : ∀ x, 0 < G.dist x (ρ x) →
      G.dist (parent x) (ρ (parent x)) < G.dist x (ρ x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hpar x hx
    have hρe : ρ (parent x) = ρ x := hρ' (parent x) x h1.symm.reachable
    rw [hρe]
    omega
  refine ⟨parent, fun v => G.dist v (ρ v), ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    exact (hr v).dist_eq_zero_iff
  · intro v hv
    have hv' : 0 < G.dist v (ρ v) := hv
    obtain ⟨h1, -⟩ := hpar v hv'
    exact ⟨hadjT v (parent v) h1, hdec v hv'⟩
  · intro e he
    induction e using Sym2.ind with
    | mk a b =>
      have hab : a ≠ b := fun h => hd _ he (Sym2.mk_isDiag_iff.2 h)
      have hadj : G.Adj a b := (SimpleGraph.fromEdgeSet_adj _).2 ⟨Finset.mem_coe.2 he, hab⟩
      have hρab : ρ a = ρ b := hρ' a b hadj.reachable
      have hbρ : ρ b = ρ a := hρab.symm
      rcases sgt1_dist_adj ha hadj (hr a) with h | h
      · refine ⟨a, ?_, ?_⟩
        · show 0 < G.dist a (ρ a)
          omega
        · have hpos : 0 < G.dist a (ρ a) := by omega
          obtain ⟨h1, h2⟩ := hpar a hpos
          have hb' : G.dist b (ρ a) + 1 = G.dist a (ρ a) := by omega
          have heq : b = parent a := sgt1_unique ha hadj h1 (hr a) hb' h2
          rw [← heq]
      · refine ⟨b, ?_, ?_⟩
        · show 0 < G.dist b (ρ b)
          rw [hbρ]
          omega
        · have hpos : 0 < G.dist b (ρ b) := by
            rw [hbρ]
            omega
          obtain ⟨h1, h2⟩ := hpar b hpos
          have hb : G.dist a (ρ b) + 1 = G.dist b (ρ b) := by
            rw [hbρ]
            omega
          have heq : a = parent b := sgt1_unique ha hadj.symm h1 (hr b) hb h2
          rw [← heq, Sym2.eq_swap]
  · intro v w hv hw hs
    have hv' : 0 < G.dist v (ρ v) := hv
    have hw' : 0 < G.dist w (ρ w) := hw
    rcases Sym2.eq_iff.1 hs with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have A := hdec w hw'
      have B := hdec v hv'
      subst h1
      rw [h2] at B
      omega
  · intro v
    show G.dist v (ρ v) ≤ T.card
    obtain ⟨P, hP, hl⟩ := (hr v).exists_path_of_dist
    rw [← hl]
    exact sgt1_path_card P hP

end RieszChaos.ProofsB
