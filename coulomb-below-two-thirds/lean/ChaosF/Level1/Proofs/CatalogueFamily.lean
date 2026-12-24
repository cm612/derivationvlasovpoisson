module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
namespace ChaosF.Proofs
universe u v

theorem catalogue_family_tail_proof {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {N : ℕ}
    {Fam : Type} [Fintype Fam] {ι : Type v} [Fintype ι] (support : Fam → ι → Finset (Fin N))
    (W : Fam → ι → Set (Fin N → α)) (hW : ∀ c a, MeasurableSet (W c a))
    (hdep : ∀ c a (Z Z' : Fin N → α), (∀ i ∈ support c a, Z i = Z' i) → (Z ∈ W c a ↔ Z' ∈ W c a))
    {m : ℝ} {b : ℕ} (hb : 1 ≤ b) (hmean : ∀ c, ∑ a, ((Measure.pi fun _ : Fin N => μ) (W c a)).toReal ≤ m)
    (hmb : Real.exp 2 * m ≤ b)
    (hT2 : ∀ c, (Measure.pi fun _ : Fin N=>μ)
       {Z | ∃ s : Finset ι, s.card=b ∧ (s:Set ι).PairwiseDisjoint (support c) ∧ ∀ a∈s,Z∈W c a} ≤
       ENNReal.ofReal ((∑ a,((Measure.pi fun _ : Fin N=>μ) (W c a)).toReal)^b/(b.factorial:ℝ)))
    (hfact : ∀ {m' : ℝ} {b' : ℕ}, 0≤ m'→1≤ b'→Real.exp 2*m'≤ b'→m' ^ b'/(b'.factorial:ℝ)≤Real.exp (-(b':ℝ))) :
    (Measure.pi fun _ : Fin N => μ)
        {Z | ∃ c : Fam, ∃ s : Finset ι, s.card = b ∧ (s : Set ι).PairwiseDisjoint (support c) ∧ ∀ a ∈ s, Z ∈ W c a} ≤
      ENNReal.ofReal ((Fintype.card Fam : ℝ) * Real.exp (-(b : ℝ))) := by
  classical
  let P := Measure.pi (fun _ : Fin N=>μ)
  let A (c : Fam) := {Z : Fin N→α|∃ s : Finset ι,s.card=b∧(s : Set ι).PairwiseDisjoint (support c)∧∀ a∈s,Z∈W c a}
  have he : {Z : Fin N→α|∃ c : Fam,∃ s : Finset ι,s.card=b∧(s : Set ι).PairwiseDisjoint (support c)∧∀ a∈s,Z∈W c a} = ⋃ c,A c := by
    ext Z
    simp [A]
  rw [he]
  calc P (⋃ c,A c) ≤ ∑ c,P (A c) := measure_iUnion_fintype_le P A
    _ ≤ ∑ _c : Fam,ENNReal.ofReal (Real.exp (-(b:ℝ))) := by
      apply Finset.sum_le_sum
      intro c hc
      refine (hT2 c).trans (ENNReal.ofReal_le_ofReal ?_)
      apply hfact (Finset.sum_nonneg fun _ _=>ENNReal.toReal_nonneg) hb
      exact (mul_le_mul_of_nonneg_left (hmean c) (Real.exp_pos _).le).trans hmb
    _ = _ := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>(Real.exp_pos _).le)]
      simp

end ChaosF.Proofs
