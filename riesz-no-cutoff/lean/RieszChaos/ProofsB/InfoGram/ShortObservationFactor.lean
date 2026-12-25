module

public import RieszChaos.Information.PosteriorDefs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The observed fraction has a bounded Fisher matrix cost -/

@[expose] public section
namespace RieszChaos.ProofsB
open Matrix
open scoped RealInnerProductSpace

/-- Passing from the whole-population Gram difference to the observed
fraction costs no more than the product of the fraction loss and the
matrix dimension in Hilbert--Schmidt norm. -/
theorem infoGram_observation_factor_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (b : Fin n→E) (U : E→L[ℝ] E)
    {p D M : ℝ} (hp : p≤1) (hD : 0≤D) (hM : 0≤M)
    (hb : ∀ i,‖b i‖≤D) (hU : ‖U‖≤M) :
    matrixHSSq (fun i j=>(p-1)*inner ℝ (U (b i)) (U (b j))) ≤
      ((n:ℝ)*(1-p)*(M*D)^2)^2 := by
  have hu (i : Fin n) : ‖U (b i)‖≤M*D :=
    (U.le_opNorm _).trans (mul_le_mul hU (hb i) (norm_nonneg _) hM)
  have h (i j : Fin n) : |(p-1)*inner ℝ (U (b i)) (U (b j))|≤(1-p)*(M*D)^2 := by
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr hp),neg_sub]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp)
    have hh := (abs_real_inner_le_norm (U (b i)) (U (b j))).trans
      (mul_le_mul (hu i) (hu j) (norm_nonneg _) (mul_nonneg hM hD))
    simpa only [pow_two] using hh
  unfold matrixHSSq
  calc
    _ ≤ ∑ _i : Fin n,∑ _j : Fin n, ((1-p)*(M*D)^2)^2 := by
      refine Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>?_
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    _ = _ := by simp [nsmul_eq_mul]; ring

end RieszChaos.ProofsB
