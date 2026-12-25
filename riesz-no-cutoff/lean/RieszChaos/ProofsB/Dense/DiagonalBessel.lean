module

public import RieszChaos.Information.PosteriorDefs
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! # Dimension-free HS bound for the compressed diagonal block -/

@[expose] public section
namespace RieszChaos.ProofsB
open scoped RealInnerProductSpace

/-- Compression in an orthonormal family of normalized tensor bumps
cannot increase the squared L² kernel norm. No count factor is lost. -/
theorem dense_diagonal_bessel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (g : Fin n × Fin n → E) (hg : Orthonormal ℝ g) (x : E) :
    matrixHSSq (fun i j => inner ℝ (g (i,j)) x) ≤ ‖x‖^2 := by
  have H := hg.sum_inner_products_le (s := Finset.univ) x
  change (∑ i : Fin n, ∑ j : Fin n, (inner ℝ (g (i,j)) x)^2) ≤ ‖x‖^2
  simp only [Real.norm_eq_abs, sq_abs] at H
  simpa only [Fintype.sum_prod_type] using H

end RieszChaos.ProofsB
