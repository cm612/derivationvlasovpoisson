module

public import RieszChaos.ProofsB.Cut.BlockMass
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open Finset MeasureTheory
open scoped BigOperators

/-- A summand of the incident square, with a specified shared mark. -/
noncomputable def cut_tree_incident_slot {N : ℕ} {ι : Type*} (p : ι → ℝ)
    (B : ι → Finset (Fin N)) (a : Fin N × ι × ι) : ℝ :=
  (if a.1 ∈ B a.2.1 then |p a.2.1| else 0) * (if a.1 ∈ B a.2.2 then |p a.2.2| else 0)

/-- The exact positive expansion of the incident moment, with block
occurrences kept ordered even when their labels coincide. -/
theorem cut_tree_incident_expansion {N : ℕ} {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (B : ι → Finset (Fin N)) (r : ℕ) :
    cut_J p B univ ^ r = ∑ a : Fin r → (Fin N × ι × ι), ∏ t, cut_tree_incident_slot p B (a t) := by
  classical
  have hJ : cut_J p B univ = ∑ a : Fin N × ι × ι, cut_tree_incident_slot p B a := by
    simp only [cut_J,cut_incident,cut_tree_incident_slot,Fintype.sum_prod_type,pow_two,
      Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => mul_comm _ _
  rw [hJ]
  calc
    _ = ∏ _ : Fin r, ∑ a : Fin N × ι × ι, cut_tree_incident_slot p B a := by simp
    _ = _ := Fintype.prod_sum _

/-- Integrate each positive assignment with its configuration and
normalization factors kept in the corresponding summand. -/
theorem cut_tree_incident_integral {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure Ω) (p : ι → Ω → ℝ) (B : ι → Finset (Fin N)) (r : ℕ)
    (h : ∀ a : Fin r → (Fin N × ι × ι),
      Integrable (fun x => ∏ t, cut_tree_incident_slot (fun e => p e x) B (a t)) μ) :
    (∫ x, cut_J (fun e => p e x) B univ ^ r ∂μ) =
      ∑ a : Fin r → (Fin N × ι × ι), ∫ x, ∏ t, cut_tree_incident_slot (fun e => p e x) B (a t) ∂μ := by
  simp_rw [cut_tree_incident_expansion]
  exact integral_finsetSum _ fun a _ => h a

end RieszChaos.ProofsB
