module

public import RieszChaos.ProofsB.VarSup.EncounterLp
public import RieszChaos.ProofsB.VarSup.EncounterIndex
public import RieszChaos.ProofsB.VarSup.GramFrame
public import RieszChaos.ProofsB.VarSup.GramError
public import RieszChaos.Information.PosteriorDefs

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory

/-- The uncentred bump square masses and the means control the centred Gram matrix. -/
theorem varSup_grid_frame {μ : Measure Phase} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) (c C r : ℝ) (hc : 0 < c) (hr : r ≤ 1)
    (hlo : ∀ i, c ≤ ∫ z, (varSupBumpAt m (varSupSite m i) z) ^ 2 ∂μ)
    (hup : ∀ i, (∫ z, (varSupBumpAt m (varSupSite m i) z) ^ 2 ∂μ) ≤ C)
    (hmass : (∑ i : Fin (varSupDim m), (∫ z, varSupBumpAt m (varSupSite m i) z ∂μ) ^ 2 /
      (∫ z, (varSupBumpAt m (varSupSite m i) z) ^ 2 ∂μ)) ≤ r) :
    matrixSpectralBounds ((1 - r) * c) C
      (varSupGram (fun i => varSupBumpLp μ m (varSupSite m i))) := by
  let ell := varSupDim m
  let b (i : Fin ell) := varSupBumpAt m (varSupSite m i)
  let A (i : Fin ell) := ∫ z, (b i z) ^ 2 ∂μ
  let M (i : Fin ell) := ∫ z, b i z ∂μ
  let G := varSupGram (fun i : Fin ell => varSupBumpLp μ m (varSupSite m i))
  have hA (i) : 0 < A i := hc.trans_le (hlo i)
  have hprod (i j : Fin ell) (hij : i ≠ j) (z : Phase) : b i z * b j z = 0 := by
    by_contra hn
    have hs := (varSup_sites_spec hm).2.2.1 _ (varSup_site_mem m i)
      _ (varSup_site_mem m j) (fun h => hij (varSup_site_injective m h))
    have hi := varSup_bump_dist hm (left_ne_zero_of_mul hn)
    have hj := varSup_bump_dist hm (right_ne_zero_of_mul hn)
    have hd := dist_triangle (varSupSite m i) z (varSupSite m j)
    rw [dist_comm (varSupSite m i) z] at hd
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from hm)
    have hhalf : (1 : ℝ) / (2 * (m : ℝ)) + 1 / (2 * (m : ℝ)) = 1 / (m : ℝ) := by
      field_simp
      ring
    exact (not_lt_of_ge hs) ((hd.trans_lt (add_lt_add hi hj)).trans_eq hhalf)
  have hentry (i j : Fin ell) : G i j = (if i = j then A i else 0) - M i * M j := by
    change inner ℝ (varSupBumpLp μ m (varSupSite m i))
      (varSupBumpLp μ m (varSupSite m j)) = _
    rw [varSup_bump_gram_entry]
    congr 1
    by_cases hij : i = j
    · subst j
      simp [A, b, pow_two]
    · rw [ite_eq_right hij]
      change (∫ z, b i z * b j z ∂μ) = 0
      simp [hprod i j hij]
  have hquad (v : ParameterSpace ell) :
      matrixQuad G v = (∑ i, (v i) ^ 2 * A i) - (∑ i, v i * M i) ^ 2 := by
    have hdiag (i : Fin ell) : (∑ j, (if i = j then A i else 0) * v j) = A i * v i := by
      simp [ite_mul]
    simp only [matrixQuad, hentry, sub_mul, Finset.sum_sub_distrib, hdiag, mul_sub]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [pow_two, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  change matrixSpectralBounds ((1 - r) * c) C G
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

end RieszChaos.ProofsB
