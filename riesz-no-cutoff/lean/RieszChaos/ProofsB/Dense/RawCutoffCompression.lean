module

public import RieszChaos.ProofsB.Dense.GridRawOrthonormal

/-! # Compression of the cutoff-loss operator in the actual raw grid -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped RealInnerProductSpace

/-- Recover the unnormalized compression from the orthonormal grid at
the cost of two bounded bump denominators and no additional dimension. -/
theorem dense_raw_cutoff_compression (μ : Measure Phase) [IsFiniteMeasure μ]
    {m : ℕ} (hm : 0 < m) {R C D : ℝ} (hR : 0≤R) (hC : 0≤C) (hD : 0≤D)
    (hpos : ∀ a ∈ tbCentres R m, 0 < tbDen μ m a)
    (hD' : ∀ a ∈ tbCentres R m, tbDen μ m a≤D)
    (S : Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 μ) (hS : ‖S‖≤C*((m:ℝ)^4)⁻¹) :
    matrixHSSq (fun i j => inner ℝ (denseRawBumpLp μ m (tbCen R m i))
        (S (denseRawBumpLp μ m (tbCen R m j)))) ≤
      D^2*((2*R+5)^6*C^2*((m:ℝ)^2)⁻¹) := by
  let n := Fintype.card {z // z∈tbCentres R m}
  let g (i : Fin n) := denseUnitBumpLp μ m (tbCen R m i)
  let F (i : Fin n) := denseRawBumpLp μ m (tbCen R m i)
  let d (i : Fin n) := tbDen μ m (tbCen R m i)
  have hd (i) : 0<d i := hpos _ (tbCen_mem R m i)
  have hDu (i) : d i≤D := hD' _ (tbCen_mem R m i)
  have hF (i) : F i = Real.sqrt (d i) • g i := by
    dsimp only [g,denseUnitBumpLp,d]
    rw [smul_smul,mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hd i)),one_smul]
  have hn : (n:ℝ)≤(2*R+5)^6*(m:ℝ)^6 := by
    dsimp only [n]
    rw [card_tbCen]
    exact tb_centres_card hR (by omega)
  have hg : Orthonormal ℝ g := dense_raw_grid_orthonormal μ hm R hpos
  calc
    _ ≤ D^2*matrixHSSq (fun i j=>inner ℝ (g i) (S (g j))) := by
      unfold matrixHSSq
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>?_
      change (inner ℝ (F i) (S (F j)))^2 ≤ D^2*(inner ℝ (g i) (S (g j)))^2
      rw [hF i,hF j,S.map_smul,real_inner_smul_left,real_inner_smul_right]
      simp only [mul_pow, Real.sq_sqrt (hd i).le, Real.sq_sqrt (hd j).le]
      have h := mul_le_mul (hDu i) (hDu j) (hd j).le hD
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simpa only [pow_two] using h) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (dense_cutoff_grid_compression hm hR hC hn g hg S hS) (sq_nonneg _)

end RieszChaos.ProofsB
