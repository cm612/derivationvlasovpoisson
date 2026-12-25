module

public import RieszChaos.ProofsB.Dense.DiagonalBessel
public import RieszChaos.Proofs.TbGrid

/-! # An operator cutoff loss pays only the square root of the grid size -/

@[expose] public section
namespace RieszChaos.ProofsB
open scoped RealInnerProductSpace

/-- Bessel in the output index leaves one copy of the dimension, not two,
in the squared Hilbert–Schmidt norm of a compressed bounded operator. -/
theorem dense_compression_opnorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (g : Fin n→E) (hg : Orthonormal ℝ g) (T : E→L[ℝ] E) :
    matrixHSSq (fun i j=>inner ℝ (g i) (T (g j))) ≤ (n:ℝ)*‖T‖^2 := by
  calc
    _ = ∑ j : Fin n,∑ i : Fin n, (inner ℝ (g i) (T (g j)))^2 := by
      unfold matrixHSSq
      exact Finset.sum_comm
    _ ≤ ∑ j : Fin n,‖T‖^2 := by
      apply Finset.sum_le_sum
      intro j _
      have h := hg.sum_inner_products_le (s:=Finset.univ) (T (g j))
      simp only [Real.norm_eq_abs,sq_abs] at h
      exact h.trans (pow_le_pow_left₀ (norm_nonneg _)
        (by simpa only [hg.norm_eq_one j,mul_one] using T.le_opNorm (g j)) 2)
    _ = _ := by simp [nsmul_eq_mul]

/-- Mesh (m^{-4}) at a six-dimensional (m)-grid gives a vanishing
(O(m^{-1})) Hilbert–Schmidt error after compression. -/
theorem dense_cutoff_grid_compression {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n m : ℕ} (hm : 0<m) {R C : ℝ} (hR : 0≤R) (hC : 0≤C)
    (hn : (n:ℝ)≤(2*R+5)^6*(m:ℝ)^6)
    (g : Fin n→E) (hg : Orthonormal ℝ g) (T : E→L[ℝ] E)
    (hT : ‖T‖≤C*((m:ℝ)^4)⁻¹) :
    matrixHSSq (fun i j=>inner ℝ (g i) (T (g j))) ≤ (2*R+5)^6*C^2*((m:ℝ)^2)⁻¹ := by
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  calc
    _ ≤ (n:ℝ)*‖T‖^2 := dense_compression_opnorm g hg T
    _ ≤ ((2*R+5)^6*(m:ℝ)^6)*(C*((m:ℝ)^4)⁻¹)^2 :=
      mul_le_mul hn (pow_le_pow_left₀ (norm_nonneg _) hT 2) (by positivity) (by positivity)
    _ = _ := by field_simp

end RieszChaos.ProofsB
