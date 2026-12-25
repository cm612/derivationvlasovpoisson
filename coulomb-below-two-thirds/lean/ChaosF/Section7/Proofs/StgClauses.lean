module

public import ChaosF.Section7.Proofs.StgBudget
public import ChaosF.Section7.Proofs.StgSrcA

/-! # Strong edges: the four clauses as separate statements (Job SE)

`StrongEdges` (RestartDefs.lean l.171) is the conjunction of four clauses `third`, `partner`, `source`, `direct`.
Here each clause is a predicate `stg_*` with the same body, `stg_strong_iff` splits the structure, and the clauses
are proved as `OnArray` theorems in StgThird.lean, StgPartner.lean, StgSource.lean and StgDirect.lean.
The assembly of the four `OnArray` clauses into `ChaosF.S7.strong_edges_test` is in StgAll.lean.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

/-- Clause `third` (TeX L7225-7300): fine pairs `ij` with a near third label `l` of large displacement. -/
def stg_third {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (κ Λ Λ₁ c : ℝ) (S₀ S : Finset (Fin N)) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ∃ l, l ≠ j ∧ Ne F L back Z S₀ i l ∧
    scRf N ≤ L.I.pr F.E back (Z i) (Z l) ∧ L.I.pr F.E back (Z i) (Z l) * L.I.pu F.E back (Z i) (Z l) ≤ Λ * (charge N * scTau N / scRf N)),
    Uw F L back Z y κ z (Icc L.I.b L.T') i j ≤ tiny L c

/-- Clause `partner`: pairs with a short or a slow predictor distance. -/
def stg_partner {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (κ Λ Λ₁ c : ℝ) (S₀ S : Finset (Fin N)) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => L.I.pr F.E back (Z i) (Z j) ≤ Λ * scRdir N ∨
    L.I.pr F.E back (Z i) (Z j) * L.I.pu F.E back (Z i) (Z j) ≤ Λ * (charge N * scTau N / scRf N)),
    Uw F L back Z y κ z (Icc L.I.b L.T') i j ≤ tiny L c

/-- Clause `source`: pairs with a third label `k` which has a source of large displacement `l`. -/
def stg_source {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (κ Λ Λ₁ c : ℝ) (S₀ S : Finset (Fin N)) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => ∃ k ∈ S, k ≠ i ∧ k ≠ j ∧ ∃ l, l ≠ i ∧ l ≠ j ∧
    Ne F L back Z S₀ k l ∧ let y₁ := Λ * scTau N * L.I.pb F.E back (Z k) (Z l)
    scRf N ≤ y₁ ∧ ∃ t ∈ Icc F.α F.θ, ‖(F.rel (L.I.from' back) Z i k t).1‖ ≤ y₁),
    Uw F L back Z y κ z (Icc L.I.b L.T') i j ≤ tiny L c

/-- Clause `direct`: the direct force of a partner at a large predictor distance. -/
def stg_direct {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (κ Λ Λ₁ c : ℝ) (S₀ S : Finset (Fin N)) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir N ≤ L.I.pr F.E back (Z i) (Z j)),
    Ww F L back Z y κ z (Icc L.I.b L.T') i j *
    (let r := L.I.pr F.E back (Z i) (Z j); let u := spd F L back Z i j;
      charge N / r ^ 2 * min L.I.h (r / u) * (L.I.h + min (scTau N) (r / u))) ≤ Λ₁ * L.I.h

/-- The structure `StrongEdges` is the conjunction of the four clauses. -/
theorem stg_strong_iff {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (κ Λ Λ₁ c : ℝ) (S₀ S : Finset (Fin N)) :
    StrongEdges F L back Z y κ Λ Λ₁ c S₀ S ↔ stg_third F L back Z y κ Λ Λ₁ c S₀ S ∧
      stg_partner F L back Z y κ Λ Λ₁ c S₀ S ∧ stg_source F L back Z y κ Λ Λ₁ c S₀ S ∧
      stg_direct F L back Z y κ Λ Λ₁ c S₀ S :=
  ⟨fun h => ⟨h.third, h.partner, h.source, h.direct⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- The weighted clause of `Tubes` (`Tubes.weighted`, RestartDefs), as a predicate on one array: the weighted
number of fine pairs `ij` with a visit of `i` to the tube of `w` at scales `(y₁, u)`, with `Ww` (`Uw = z Ww`). -/
def stg_tubes_weighted {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (y : Fin N → Fin N → ℝ → Pos)
    (κ Λ₁ : ℝ) (S : Finset (Fin N)) : Prop :=
  ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ (w : Phase) (y₁ u t₁ t₂ : ℝ), F.α ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ F.θ →
    (t₂ - t₁) * (1 + ‖w.2‖) ≤ scTau N → scRf N ≤ y₁ → y₁ / scTau N ≤ u →
    ∑ i ∈ S.filter (Hits F L back Z w y₁ u t₁ t₂), ∑ j ∈ S.erase i, Ww F L back Z y κ z (Icc L.I.b L.T') i j ≤
      Λ₁ * (charge N / z ^ 2 + if y₁ ≤ scTau N then N * scTau N ^ 2 * y₁ ^ 2 * min 1 (u ^ 4) else N * scTau N * y₁ ^ 3)

end ChaosF.Proofs
