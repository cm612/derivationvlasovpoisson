module

public import RieszChaos.ProofsB.ZeroSub.ZskConvergence

/-! # Hilbert–Schmidt kernels in the common Lebesgue space -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- The Hilbert–Schmidt integral in the density law equals the Lebesgue
square integral of the lifted kernel, including on the zero set. -/
theorem zsk_hilbertSchmidtKernel_iff {f : ℝ → Phase → ℝ} {t : ℝ}
    {K : Phase → Phase → ℝ} (hf : Measurable (f t)) (hn : ∀ z, 0 ≤ f t z)
    (hK : Measurable (Function.uncurry K)) :
    IsHilbertSchmidtKernel (vlasovMeasure f t) K ↔
      ∫⁻ p, ‖zsbLift (f t) K p‖ₑ ^ 2 ∂volume < ⊤ := by
  rw [IsHilbertSchmidtKernel, memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num)
    (by norm_num) hK.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  have hD : Measurable (fun p : Phase × Phase =>
      ENNReal.ofReal (f t p.1) * ENNReal.ofReal (f t p.2)) :=
    (hf.comp measurable_fst).ennreal_ofReal.mul (hf.comp measurable_snd).ennreal_ofReal
  rw [vlasovMeasure, prod_withDensity hf.ennreal_ofReal hf.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ hD (hK.eNorm.pow_const 2),
    ← Measure.volume_eq_prod]
  have heq : (∫⁻ p : Phase × Phase,
      (ENNReal.ofReal (f t p.1) * ENNReal.ofReal (f t p.2)) *
        ‖Function.uncurry K p‖ₑ ^ 2 ∂volume) =
      ∫⁻ p, ‖zsbLift (f t) K p‖ₑ ^ 2 ∂volume := by
    apply lintegral_congr
    intro p
    have hp : 0 ≤ f t p.1 * f t p.2 := mul_nonneg (hn _) (hn _)
    rw [zsbLift, eNorm_mul, mul_pow, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hp, ENNReal.ofReal_mul (hn _)]
    rfl
  simpa only [← heq, Pi.mul_apply]

#print axioms zsk_hilbertSchmidtKernel_iff

end RieszChaos.ProofsB
