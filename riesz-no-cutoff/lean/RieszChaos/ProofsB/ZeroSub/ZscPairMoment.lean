module

public import RieszChaos.ProofsB.VarSup.ProcessQuadMoment

/-! # Pair path increments for square-integrable centred kernels -/

@[expose] public section

open MeasureTheory Filter

namespace RieszChaos.ProofsB

theorem zsc_pair_moment {μ : Measure Phase} [IsProbabilityMeasure μ] {n : ℕ}
    {K J : Phase → Phase → ℝ} (hm : Measurable (Function.uncurry (K - J)))
    (h2 : MemLp (Function.uncurry (K - J)) 2 (μ.prod μ))
    (hc : IsSeparatelyCentred μ (K - J)) (c d L r : ℝ)
    (hK : kernelHSNorm μ (K - J) ≤ L * r) (hc' : |c - d| ≤ L * r) :
    Integrable (fun z : Config n => ((pairKernelAverage K z + c) -
      (pairKernelAverage J z + d)) ^ 2) (productMeasure μ n) ∧
    (∫ z : Config n, ((pairKernelAverage K z + c) -
      (pairKernelAverage J z + d)) ^ 2 ∂productMeasure μ n) ≤ 4 * L ^ 2 * r ^ 2 := by
  let ν := productMeasure μ n
  let _ : IsProbabilityMeasure ν :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => μ)))
  let X (z : Config n) := pairKernelAverage (K - J) z
  let a := c - d
  have hX := varSup_process_pair_l2 (K := K - J) hm h2 hc n
  have hmX : Measurable X := measurable_pairKernelAverage hm
  have hmemX := (memLp_two_iff_integrable_sq hmX.aestronglyMeasurable).2 hX.1
  have hint : Integrable (fun z => (X z + a)^2) ν :=
    (hmemX.add (memLp_const a)).integrable_sq
  have he (z : Config n) : (pairKernelAverage K z + c) -
      (pairKernelAverage J z + d) = X z + a := by
    unfold X a
    change _ = pairKernelAverage (fun x y => K x y - J x y) z + (c - d)
    rw [← varSup_quad_pair_sub]
    ring
  simp only [he]
  refine ⟨hint, ?_⟩
  have ha : a^2 ≤ L^2 * r^2 := by
    rw [← mul_pow, ← sq_abs a]
    exact pow_le_pow_left₀ (abs_nonneg _) hc' 2
  have hk : (∫ z, X z ^ 2 ∂ν) ≤ L^2 * r^2 := by
    refine hX.2.trans ?_
    change kernelHSNormSq μ (K - J) ≤ _
    rw [← kernelHSNorm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (kernelHSNorm_nonneg _ _) hK 2
  calc
    (∫ z, (X z + a)^2 ∂ν) ≤ ∫ z, 2 * X z ^ 2 + 2 * a ^ 2 ∂ν := by
      apply integral_mono hint ((hX.1.const_mul 2).add (integrable_const (2 * a^2)))
      intro z
      change (X z + a)^2 ≤ 2 * X z ^ 2 + 2 * a ^ 2
      nlinarith only [sq_nonneg (X z - a)]
    _ = 2 * (∫ z, X z ^ 2 ∂ν) + 2 * a ^ 2 := by
      rw [integral_add (hX.1.const_mul 2) (integrable_const (2 * a^2)), integral_const_mul]
      simp [X, ν]
    _ ≤ _ := by nlinarith only [hk, ha]

#print axioms zsc_pair_moment

end RieszChaos.ProofsB
