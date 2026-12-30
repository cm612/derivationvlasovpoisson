module

public import RieszChaos.ProofsB.Cut.PackTuple
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Finset
open scoped Classical

/-- Convert a fixed-tuple signed estimate into the disjoint contribution.
The cardinality here counts blocks, before forming the ordered tuple. -/
theorem cut_pack_integral_conditional {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [Fintype ι] {N r : ℕ} (p : ι → X → ℝ) (B : ι → Finset (Fin N))
    {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ f : Fin r → ι, Pairwise (fun i j => Disjoint (B (f i)) (B (f j))) →
      Integrable (fun x => ∏ i, p (f i) x) μ ∧ |∫ x, (∏ i, p (f i) x) ∂μ| ≤ C) :
    Integrable (fun x => cut_pack (fun e => p e x) B r univ) μ ∧
    |∫ x, cut_pack (fun e => p e x) B r univ ∂μ| ≤ (Fintype.card ι : ℝ)^r * C := by
  let G := fun (f : Fin r → ι) (x : X) =>
    if cut_allowed B univ f then ∏ i, p (f i) x else 0
  have h (f : Fin r → ι) : Integrable (G f) μ ∧ |∫ x, G f x ∂μ| ≤ C := by
    unfold G
    by_cases hd : cut_allowed B univ f
    · simp only [ite_eq_left hd]
      exact hs f hd.2
    · simp only [ite_eq_right hd, integral_zero, abs_zero]
      exact ⟨integrable_zero _ _ _,hC⟩
  have he (x : X) : cut_pack (fun e => p e x) B r univ = ∑ f, G f x :=
    cut_pack_tuple B _ r univ
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun f _ => (h f).1), ?_⟩
  rw [integral_finsetSum _ (fun f _ => (h f).1)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _f : Fin r → ι, C := sum_le_sum fun f _ => (h f).2
    _ = _ := by simp [Fintype.card_fun]

end RieszChaos.ProofsB
