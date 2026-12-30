module

public import RieszChaos.ProofsB.ZeroSub.ZskHS
public import RieszChaos.ProofsB.VarSup.ProcessPairL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # From the common Lebesgue norm to the centered particle pair statistic -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

theorem zsc_lift_norm {g : Phase → ℝ} {K : Phase → Phase → ℝ}
    (hg : Measurable g) (hn : ∀ z, 0 ≤ g z) (hK : Measurable (Function.uncurry K)) :
    eLpNorm (Function.uncurry K) 2 ((vlasovMeasure (fun _ => g) 0).prod
      (vlasovMeasure (fun _ => g) 0)) = eLpNorm (zsbLift g K) 2 volume := by
  have hLift : Measurable (zsbLift g K) :=
    (Real.continuous_sqrt.measurable.comp ((hg.comp measurable_fst).mul
      (hg.comp measurable_snd))).mul hK
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hK.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hLift.aestronglyMeasurable]
  simp only [eLpNorm', ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  congr 1
  have hD : Measurable (fun p : Phase × Phase =>
      ENNReal.ofReal (g p.1) * ENNReal.ofReal (g p.2)) :=
    (hg.comp measurable_fst).ennreal_ofReal.mul (hg.comp measurable_snd).ennreal_ofReal
  rw [vlasovMeasure, prod_withDensity hg.ennreal_ofReal hg.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ hD (hK.eNorm.pow_const 2),
    ← Measure.volume_eq_prod]
  apply lintegral_congr
  intro p
  dsimp only [Pi.mul_apply]
  have hp : 0 ≤ g p.1 * g p.2 := mul_nonneg (hn _) (hn _)
  rw [zsbLift, eNorm_mul, mul_pow, Real.eNorm_eq_ofReal (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hp, ENNReal.ofReal_mul (hn _)]
  rfl

theorem zsc_lift_pair_tail {g : Phase → ℝ} {K : Phase → Phase → ℝ}
    (hg : Measurable g) (hn : ∀ z, 0 ≤ g z) (hK : Measurable (Function.uncurry K))
    (hprob : IsProbabilityMeasure (vlasovMeasure (fun _ => g) 0))
    (hc : IsSeparatelyCentred (vlasovMeasure (fun _ => g) 0) K)
    (n : ℕ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (hL : eLpNorm (zsbLift g K) 2 volume ≤ ENNReal.ofReal r) :
    initialProductLaw g n {z | ε < |pairKernelAverage K z|} ≤ ENNReal.ofReal (r^2 / ε^2) := by
  let μ := vlasovMeasure (fun _ => g) 0
  let _ : IsProbabilityMeasure μ := hprob
  let ν := productMeasure μ n
  have _ : IsProbabilityMeasure ν := isProbabilityMeasure_initialProductLaw hprob
  have hnorm : eLpNorm (Function.uncurry K) 2 (μ.prod μ) ≤ ENNReal.ofReal r :=
    (zsc_lift_norm hg hn hK).trans_le hL
  have h2 : MemLp (Function.uncurry K) 2 (μ.prod μ) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hnorm.trans_lt ENNReal.ofReal_lt_top)
  have hL' : (∫ p : Phase × Phase, (K p.1 p.2)^2 ∂μ.prod μ) ≤ r^2 := by
    have hle := pow_le_pow_left hnorm (2 : ℕ)
    rw [← ENNReal.ofReal_pow hr] at hle
    have hleft : eLpNorm (Function.uncurry K) 2 (μ.prod μ) ^ 2 =
        ENNReal.ofReal (∫ p : Phase × Phase, (K p.1 p.2)^2 ∂μ.prod μ) := by
      rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hK.aestronglyMeasurable, eLpNorm', ENNReal.toReal_ofNat,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
      calc
        _ = ∫⁻ p : Phase × Phase, ENNReal.ofReal (Function.uncurry K p ^ 2) ∂μ.prod μ := by
          apply lintegral_congr
          intro p
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
        _ = _ := (ofReal_integral_eq_lintegral_ofReal h2.integrable_sq
          (Eventually.of_forall fun p => sq_nonneg (K p.1 p.2))).symm
    rw [hleft] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg r)).mp hle
  have hpair := varSup_process_pair_l2 hK h2 hc n
  let A : Set (Config n) := {z | ε^2 ≤ (pairKernelAverage K z)^2}
  have hm : ε^2 * ν.real A ≤ r^2 :=
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun z => sq_nonneg
      (pairKernelAverage K z)) hpair.1 (ε^2)).trans (hpair.2.trans hL')
  have hv : ν.real A ≤ r^2 / ε^2 :=
    (le_div_iff₀ (sq_pos_of_pos hε)).mpr (by simpa only [mul_comm] using hm)
  have hva : ν A ≤ ENNReal.ofReal (r^2 / ε^2) := by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      ENNReal.ofReal_le_ofReal hv
  refine (measure_mono (μ := ν) ?_).trans hva
  intro z hz
  change ε < |pairKernelAverage K z| at hz
  change ε^2 ≤ (pairKernelAverage K z)^2
  rw [← sq_abs (pairKernelAverage K z)]
  exact pow_le_pow_left₀ hε.le hz.le 2

#print axioms zsc_lift_norm
#print axioms zsc_lift_pair_tail

end RieszChaos.ProofsB
