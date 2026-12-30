module

public import RieszChaos.ProofsB.Dense.FisherCompression
public import RieszChaos.ProofsB.Dense.Scale

/-! # Keeping k of N labels costs one factor 1−k/N in compressed HS norm -/

@[expose] public section
namespace RieszChaos.Proofs
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Scaling a time Gram matrix by the observed fraction costs only
(1−p) times its Frobenius norm. -/
theorem dense_projection_hs {n : ℕ} (A : Mat n) (p : ℝ) (hp : p ≤ 1) :
    Real.sqrt (matrixHSSq (p • A-A)) = (1-p)*Real.sqrt (matrixHSSq A) := by
  have he : p • A-A=(p-1) • A := by rw [sub_smul,one_smul]
  have hscale : matrixHSSq ((p-1) • A) = (p-1)^2*matrixHSSq A := by
    unfold matrixHSSq
    simp only [Matrix.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
  rw [he,hscale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_nonpos (sub_nonpos.mpr hp)]
  ring

/-- A uniform Frobenius cap proportional to m³ costs exponentially little
at the selected marginal grid scale. -/
theorem dense_projection_le_window {n N m : ℕ} (A : Mat n) (k : ℕ→ℕ)
    (hN : 1 ≤ N) (hk : k N ≤ N) (hm : 2 ≤ m) (hgrid : Real.log (m:ℝ) ≤ denseRN k N/6)
    (C : ℝ) (hC : 0 ≤ C) (hA : Real.sqrt (matrixHSSq A) ≤ C*(m:ℝ)^3) :
    Real.sqrt (matrixHSSq (((k N:ℝ)/(N:ℝ)) • A-A))  ≤ 
      C*Real.exp (-(denseRN k N/2)) := by
  have hp : (k N:ℝ)/(N:ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0<N by omega))]
    exact_mod_cast hk
  rw [dense_projection_hs A _ hp]
  calc
    _  ≤  (1-(k N:ℝ)/(N:ℝ))*(C*(m:ℝ)^3) := mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hp)
    _ = C*((1-(k N:ℝ)/(N:ℝ))*(m:ℝ)^3) := by ring
    _  ≤  _ := mul_le_mul_of_nonneg_left (dense_marginal_grid_cost hN hk hm hgrid) hC

end RieszChaos.Proofs
