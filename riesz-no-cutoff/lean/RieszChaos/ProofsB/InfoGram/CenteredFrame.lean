module

public import RieszChaos.Information.PosteriorDefs
public import RieszChaos.Loss.TubesDefs

/-! # Quantitative frame bounds for centred localized scores -/

@[expose] public section
namespace RieszChaos
open MeasureTheory

/-- A strict mass reserve controls the subtraction of the means. The
diagonal bounds are those of the uncentred bump squares; `r` is any
uniform upper bound on the sum of squared means divided by these diagonals. -/
theorem infoGram_centered_frame {μ : Measure Phase} [IsProbabilityMeasure μ]
    {ell : ℕ} (m : ℕ) (b : Fin ell → Phase) (c C r : ℝ) (hc : 0 < c)
    (hr : r ≤ 1)
    (hdisj : ∀ i j : Fin ell, i ≠ j →
      Disjoint (Function.support (bumpAt m (b i))) (Function.support (bumpAt m (b j))))
    (hlo : ∀ i, c ≤ ∫ z, (bumpAt m (b i) z)^2 ∂μ)
    (hup : ∀ i, (∫ z, (bumpAt m (b i) z)^2 ∂μ) ≤ C)
    (hmass : (∑ i : Fin ell, (bumpMass μ m (b i))^2 /
      (∫ z, (bumpAt m (b i) z)^2 ∂μ)) ≤ r) :
    matrixSpectralBounds ((1-r)*c) C (fun i j =>
      measuredIntegralInner μ (centredBump μ m (b i)) (centredBump μ m (b j))) := by
  let A : Fin ell → ℝ := fun i => ∫ z, (bumpAt m (b i) z)^2 ∂μ
  let M : Fin ell → ℝ := fun i => bumpMass μ m (b i)
  have hA (i) : 0 < A i := hc.trans_le (hlo i)
  have hquad (v : ParameterSpace ell) :
      matrixQuad (fun i j =>
        measuredIntegralInner μ (centredBump μ m (b i)) (centredBump μ m (b j))) v =
        (∑ i : Fin ell, (v i)^2 * A i) - (∑ i : Fin ell, v i * M i)^2 := by
    rw [← centredBump_gram_quadratic m b hdisj (fun i => v i)]
    unfold matrixQuad
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  constructor
  · intro v
    let s (i : Fin ell) := Real.sqrt (A i)
    have hs (i) : s i ≠ 0 := Real.sqrt_ne_zero'.mpr (hA i)
    have H := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun i : Fin ell => v i * s i) (g := fun i => M i / s i)
    have hterm (i : Fin ell) : (v i*s i)*(M i/s i) = v i*M i := by field_simp [hs i]
    have hterm₁ (i : Fin ell) : (v i*s i)^2 = (v i)^2*A i := by
      dsimp [s]
      rw [mul_pow,Real.sq_sqrt (hA i).le]
    have hterm₂ (i : Fin ell) : (M i/s i)^2 = (M i)^2/A i := by
      dsimp [s]
      rw [div_pow,Real.sq_sqrt (hA i).le]
    have hcs : (∑ i : Fin ell, v i*M i)^2 ≤
        (∑ i : Fin ell, (v i)^2*A i) * (∑ i : Fin ell, (M i)^2/A i) := by
      simpa only [hterm,hterm₁,hterm₂] using H
    have hn : 0 ≤ ∑ i : Fin ell, (v i)^2*A i := Finset.sum_nonneg (fun i _ =>
      mul_nonneg (sq_nonneg _) (hA i).le)
    have hcs' := hcs.trans (mul_le_mul_of_nonneg_left hmass hn)
    have hl : c*(∑ i : Fin ell, (v i)^2) ≤ ∑ i : Fin ell, (v i)^2*A i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      simpa [mul_comm] using mul_le_mul_of_nonneg_right (hlo i) (sq_nonneg (v i))
    rw [matrixQuad_smul_one,hquad]
    have hh := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hr)
    nlinarith only [hh,hcs']
  · intro v
    rw [matrixQuad_smul_one,hquad]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    simpa [mul_comm] using mul_le_mul_of_nonneg_right (hup i) (sq_nonneg (v i))

end RieszChaos
