module
public import ChaosF.Section7.Proofs.SignedIncrTransportJets
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
namespace ChaosF.S7
open scoped ContDiff

/-- After normalizing distance, the chain rule for the kernel
derivative and the bilinear evaluation keep the displacement factor
in each of the first two spatial derivatives. -/
theorem signed_incr_kernel_eval_jets {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Y → Y →L[ℝ] Z) (A U : X → Y) (x : X)
    (hK : ContDiff ℝ 2 K) (hA : ContDiff ℝ 2 A) (hU : ContDiff ℝ 2 U)
    (C B V : ℝ) (hC : 0≤C) (hB : 1≤B) (hV : 0≤V)
    (hKer : ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j K (A x)‖ ≤ C)
    (hMap : ∀ j : ℕ, 1≤j → j≤2 → ‖iteratedFDeriv ℝ j A x‖ ≤ B^j)
    (hDisp : ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j U x‖ ≤ V) :
    ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j (fun y => K (A y) (U y)) x‖ ≤
      (2*C*B^2)*2^j*V := by
  have hKA : ContDiff ℝ 2 (K ∘ A) := hK.comp hA
  have hc (j : ℕ) (hj : j≤2) :
      ‖iteratedFDeriv ℝ j (K ∘ A) x‖ ≤ 2*C*B^2 := by
    have hcast : (j : ℕ∞ω)≤2 := by exact_mod_cast hj
    have hComp := norm_iteratedFDeriv_comp_le hK hA hcast x
      (fun i hi => hKer i (hi.trans hj)) (fun i hi hji => hMap i hi (hji.trans hj))
    refine hComp.trans ?_
    interval_cases j
    · norm_num
      have hb2 : 1≤B^2 := one_le_pow₀ hB
      nlinarith [mul_le_mul_of_nonneg_left hb2 hC]
    · norm_num
      have hb2 : B≤B^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hB) (show 0≤B by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hb2 hC]
    · norm_num
  intro j hj
  have hcast : (j : ℕ∞ω)≤2 := by exact_mod_cast hj
  have hh := norm_iteratedFDeriv_clm_apply hKA hU x hcast
  refine hh.trans ?_
  have hs : (∑ k ∈ Finset.range (j+1), (j.choose k : ℝ) *
      ‖iteratedFDeriv ℝ k (K ∘ A) x‖*‖iteratedFDeriv ℝ (j-k) U x‖) ≤
      ∑ k ∈ Finset.range (j+1), (j.choose k : ℝ)*(2*C*B^2)*V := by
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k≤2 := by have := Finset.mem_range.mp hk; omega
    have hkj : j-k≤2 := by omega
    gcongr
    · exact hc k hk'
    · exact hDisp (j-k) hkj
  refine hs.trans_eq ?_
  interval_cases j <;> norm_num [Finset.sum_range_succ] <;> ring

end ChaosF.S7
