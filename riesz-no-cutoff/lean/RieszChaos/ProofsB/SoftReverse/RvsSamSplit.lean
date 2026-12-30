module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

/-- Concatenation of a `k`-block and an `l`-block of marks. -/
def rvsAppend {k l : ℕ} (p : (Fin k → X) × (Fin l → X)) : Fin (k + l) → X :=
  Fin.append p.1 p.2

lemma rvsAppend_measurable {k l : ℕ} : Measurable (rvsAppend (X := X) (k := k) (l := l)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  induction i using Fin.addCases with
  | left a =>
    simp only [rvsAppend, Fin.append_left]
    exact (measurable_pi_apply a).comp measurable_fst
  | right b =>
    simp only [rvsAppend, Fin.append_right]
    exact (measurable_pi_apply b).comp measurable_snd

/-- The block-splitting map pushes the product of two product laws to the product law. -/
lemma rvsAppend_map (k l : ℕ) (P : Measure X) [IsProbabilityMeasure P] :
    ((Measure.pi fun _ : Fin k => P).prod (Measure.pi fun _ : Fin l => P)).map
        (rvsAppend (X := X) (k := k) (l := l))
      = Measure.pi fun _ : Fin (k + l) => P := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply rvsAppend_measurable (MeasurableSet.univ_pi hs)]
  have hpre : rvsAppend ⁻¹' univ.pi s
      = (univ.pi fun i : Fin k => s (Fin.castAdd l i))
        ×ˢ (univ.pi fun j : Fin l => s (Fin.natAdd k j)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, rvsAppend, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun i => by simpa using h (Fin.castAdd l i),
        fun j => by simpa using h (Fin.natAdd k j)⟩
    · rintro ⟨ha, hb⟩ i
      induction i using Fin.addCases with
      | left i => simpa using ha i
      | right j => simpa using hb j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

/-- The block-splitting map is measure preserving. -/
lemma rvsAppend_measurePreserving (k l : ℕ) (P : Measure X) [IsProbabilityMeasure P] :
    MeasurePreserving (rvsAppend (X := X) (k := k) (l := l))
      ((Measure.pi fun _ : Fin k => P).prod (Measure.pi fun _ : Fin l => P))
      (Measure.pi fun _ : Fin (k + l) => P) :=
  ⟨rvsAppend_measurable, rvsAppend_map k l P⟩

/-- The first `k` coordinates of a concatenation. -/
lemma rvsAppend_restrict {k l : ℕ} (a : Fin k → X) (b : Fin l → X) :
    (fun i : Fin k => (Fin.append a b : Fin (k + l) → X) (Fin.castAdd l i)) = a := by
  funext i; simp

end RieszChaos.ProofsB
