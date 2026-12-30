module

public import RieszChaos.ProofsB.SoftReverse.RvsGauFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- Eigenvalues of `hp` with `hp (1 + (1-p) h) = p h`. -/
lemma rvs_hp_eig {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hl : ∀ i, -1 < lam i)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : RvsV m →L[ℝ] RvsV m) (hhp : hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) = p • h)
    (i : Fin m) : hp (b i) = (p * lam i / (1 + (1 - p) * lam i)) • b i := by
  have hD := rvs_D_pos hp0 hp1 (hl i)
  have h1 := congrArg (fun T : RvsV m →L[ℝ] RvsV m => T (b i)) hhp
  simp [hb, smul_smul] at h1
  have h2 : (1 + (1 - p) * lam i) • hp (b i) = (p * lam i) • b i := by
    rw [add_smul, one_smul]
    exact h1
  rw [← inv_smul_smul₀ hD.ne' (hp (b i)), h2, smul_smul]
  congr 1
  ring

/-- Hilbert-Schmidt bound for `hp` (absolute constant 25), using only `|λᵢ| ≤ 1/8`. -/
theorem rvs_gauss_four_cond {m : ℕ} (h : RvsV m →L[ℝ] RvsV m)
    (b : OrthonormalBasis (Fin m) ℝ (RvsV m)) (lam : Fin m → ℝ)
    (hb : ∀ i, h (b i) = lam i • b i) (hlam : ∀ i, |lam i| ≤ 1 / 8)
    (hl : ∀ i, -1 < lam i)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : RvsV m →L[ℝ] RvsV m) (hhp : hp.comp ((1 : RvsV m →L[ℝ] RvsV m) + (1 - p) • h) = p • h) :
    ∫ y, (rexp (-rvsM hp - rvsQuad hp y)) ^ 4 ∂(stdGaussian (RvsV m)) ≤ rexp (25 * rvsHS hp) := by
  refine rvs_fourth_eig_le hp b _ (rvs_hp_eig h b lam hb hl p hp0 hp1 hp hhp) fun i => ?_
  have hx := abs_le.mp (hlam i)
  have hD : 7 / 8 ≤ 1 + (1 - p) * lam i := by
    nlinarith [mul_nonneg (sub_nonneg.2 hp1) (by linarith [hx.1] : (0:ℝ) ≤ lam i + 1 / 8)]
  have hDpos : 0 < 1 + (1 - p) * lam i := by linarith
  rw [abs_div, abs_mul, abs_of_nonneg hp0, abs_of_pos hDpos, div_le_iff₀ hDpos]
  nlinarith [mul_nonneg (sub_nonneg.2 hp1) (abs_nonneg (lam i)), hlam i, hD]

end RieszChaos.ProofsB
