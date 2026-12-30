module

public import RieszChaos.ProofsB.ZeroSub.ZskOperator
public import RieszChaos.ProofsB.Lead.KrnHS

/-! # Exact Hilbert–Schmidt and kernel norms in Lebesgue space -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

/-- In the common Lebesgue space, the operator Hilbert–Schmidt norm is
exactly the kernel's second norm. -/
theorem zsk_kernel_eLpNorm_eq {K : Phase → Phase → ℝ}
    {A : Lp ℝ 2 (volume : Measure Phase) →L[ℝ] Lp ℝ 2 (volume : Measure Phase)}
    (hK : MemLp (Function.uncurry K) 2 (volume : Measure (Phase × Phase)))
    (hrep : RepresentsIntegralOperator K A) (hA : IsHilbertSchmidt A) :
    eLpNorm (Function.uncurry K) 2 (volume : Measure (Phase × Phase)) =
      ENNReal.ofReal (hsNorm A hA) := by
  have hK' : MemLp (Function.uncurry K) 2
      ((volume : Measure Phase).prod volume) := by
    rwa [← Measure.volume_eq_prod]
  let u := hK.toLp (Function.uncurry K)
  have hs : ‖u‖ ^ 2 = ∫ p : Phase × Phase, (K p.1 p.2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hK.coeFn_toLp] with p hp
    simp only [Real.inner_apply]
    change u p * u p = _
    rw [hp]
    exact (pow_two _).symm
  have hn := krn_hsNorm_sq_eq hK' hrep hA
  rw [← Measure.volume_eq_prod, ← hs] at hn
  have hnorm : hsNorm A hA = ‖u‖ := by
    have hA0 := hsNorm_nonneg A hA
    have hu0 := norm_nonneg u
    nlinarith
  rw [hnorm]
  change _ = ENNReal.ofReal ‖hK.toLp (Function.uncurry K)‖
  rw [Lp.norm_toLp, ENNReal.ofReal_toReal hK.eLpNorm_lt_top.ne]

#print axioms zsk_kernel_eLpNorm_eq

end RieszChaos.ProofsB
