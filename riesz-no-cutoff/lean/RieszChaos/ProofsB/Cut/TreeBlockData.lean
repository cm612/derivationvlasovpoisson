module

public import RieszChaos.ProofsB.Cut.TrpRepeated
public import RieszChaos.ProofsB.Cut.TreeIncidentCount

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set MeasureTheory Finset

/-- One occurrence in a pure or linear row has one prediction and at
most one attached visit. -/
structure CutTreeBlock (N : ℕ) where
  i : Fin N
  j : Fin N
  k : Option (Fin N)
  pred_ne : i ≠ j
  visit_ne : ∀ v, k = some v → v ≠ i ∧ v ≠ j

def cut_tree_block_marks {N : ℕ} (a : CutTreeBlock N) : Finset (Fin N) :=
  match a.k with
  | none => {a.i,a.j}
  | some k => {a.i,a.j,k}

noncomputable def cut_tree_block_impulse (D : CutTrial) (n N : ℕ) (s : ℝ)
    (a : CutTreeBlock N) (Z : Config N) : ℝ :=
  (N:ℝ)⁻¹ * cut_triple_abs_visit D n N s a.i a.j Z *
    a.k.elim 1 (fun k => switchS D.row N (Z a.i) (Z k))

/-- The ordinary E7 incident target for a row of signed blocks with
one uniformly dominated impulse per block. -/
def cut_tree_incident_row_at (D : CutTrial) : Prop :=
  cut_uniform D (fun N => (N:ℝ)^(-192/100:ℝ)) fun n N s C =>
    ∀ (ι : Type) [Fintype ι] (A : ι ↪ CutTreeBlock N),
    (∀ a b, (A a).k.isSome = (A b).k.isSome) →
    ∀ p : ι → Config N → ℝ, (∀ a, Measurable (p a)) →
    (∀ a Z, |p a Z| ≤ cut_tree_block_impulse D n N s (A a) Z) →
    let J := fun Z => cut_J (fun a => p a Z) (fun a => cut_tree_block_marks (A a)) univ ^ 32
    Integrable J (productLaw (D.F N) s N) ∧ (∫ Z, J Z ∂productLaw (D.F N) s N) ≤ C

end RieszChaos.ProofsB
