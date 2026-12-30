module

public import RieszChaos.ProofsB.SoftReverse.RvsSamDefs
public import RieszChaos.ProofsB.SoftReverse.RvsLindMain
public import RieszChaos.ProofsB.SoftReverse.RvsLindDiag

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators

namespace RieszChaos.ProofsB

lemma wire_rpow_neg (n k : ℕ) : (n : ℝ) ^ (-(k : ℝ)) = ((n : ℝ)⁻¹) ^ k := by
  rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast, inv_pow]

/-- The Lindeberg statement `RvsLindStmt` holds, with `Cs s = 2 (s⁴ D1)^{3/4}`. -/
theorem rvsLindStmt_holds : RvsLindStmt := by
  refine ⟨fun s => 2 * (((s : ℝ) ^ 4 * rvsC4)) ^ ((3 : ℝ) / 4), ?_⟩
  intro m N s n P _ S h K R L M φ hmean hcov hK hsym hn hnS hPR hPL hHS hφ hM hB
  obtain ⟨K', hK'⟩ := hB
  have hint : Integrable (fun x : RvsV m => x) P :=
    (integrable_const K).mono' measurable_id.aestronglyMeasurable hK
  have hP : RvsMom P := by
    unfold RvsMom
    refine ⟨fun c => ?_, fun c d => ?_, fun c => ?_⟩
    · have := _root_.integral_inner (𝕜 := ℝ) hint c
      rw [hmean, inner_zero_right] at this
      exact this
    · calc ∫ y, inner ℝ c y * inner ℝ d y ∂P
          = ∫ y, inner ℝ y c * inner ℝ y d ∂P :=
            integral_congr_ae (ae_of_all _ fun y => by
              show inner ℝ c y * inner ℝ d y = inner ℝ y c * inner ℝ y d
              rw [real_inner_comm c y, real_inner_comm d y])
        _ = inner ℝ c d := hcov c d
    · refine Integrable.mono' (g := fun _ => (‖c‖ * K) ^ 4) (integrable_const _)
        (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [hK] with y hy
      rw [Real.norm_eq_abs, abs_pow]
      have h1 : |inner ℝ c y| ≤ ‖c‖ * K :=
        (abs_real_inner_le_norm c y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg c))
      exact pow_le_pow_left₀ (abs_nonneg _) h1 4
  have hL : ∀ r, ∀ᵐ z ∂(P.prod P), |inner ℝ z.1 (h r z.2)| ≤ |L| := fun r => by
    have hset : MeasurableSet {z : RvsV m × RvsV m | |inner ℝ z.1 (h r z.2)| ≤ |L|} :=
      measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const
    refine (Measure.ae_prod_iff_ae_ae hset).2 ?_
    exact (hPL r).mono fun x hx => hx.mono fun y hy => hy.trans (le_abs_self L)
  have hSym : ∀ r, (h r).IsSymmetric := fun r x y => (hsym r x y).symm
  have hHS' : ∀ r, ∑ a : Fin m, ‖h r (EuclideanSpace.single a 1)‖ ^ 2 ≤ |R| ^ 2 := fun r => by
    have := hHS r
    unfold rvsHS at this
    simp only [EuclideanSpace.basisFun_apply] at this
    rw [sq_abs]
    exact this
  have hmain := rvs_lindeberg hP h hSym (abs_nonneg R) (abs_nonneg L)
    (fun r => (hPR r).mono fun x hx => hx.trans (le_abs_self R)) hL hHS' S hn hnS φ hφ K' hK'
    M hM
  have hQ : rvsQ n |R| |L| = (n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2 := by
    have e2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
    have e3 : (-3 : ℝ) = -((3 : ℕ) : ℝ) := by norm_num
    rw [e2, e3, wire_rpow_neg, wire_rpow_neg]
    unfold rvsQ
    have a4 : |R| ^ 4 = R ^ 4 := Even.pow_abs ⟨2, rfl⟩ R
    rw [a4, sq_abs, sq_abs]
  have hC : (s : ℝ) ^ 4 * (rvsC4 * rvsQ n |R| |L|)
      = ((s : ℝ) ^ 4 * rvsC4) * ((n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2) := by
    rw [hQ]
    ring
  have hA : 0 ≤ (s : ℝ) ^ 4 * rvsC4 := mul_nonneg (by positivity) rvsC4_nonneg
  have hQnn : 0 ≤ (n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2 := by
    positivity
  beta_reduce
  calc _ ≤ 2 * M * N * rvsLindBound s n |R| |L| := hmain
    _ = 2 * ((s : ℝ) ^ 4 * rvsC4) ^ ((3 : ℝ) / 4) * M * N
          * ((n : ℝ) ^ (-2 : ℝ) * R ^ 4 + (n : ℝ) ^ (-3 : ℝ) * R ^ 2 * L ^ 2) ^ ((3 : ℝ) / 4) := by
        unfold rvsLindBound
        rw [hC, Real.mul_rpow hA hQnn]
        ring

/-- `RvsDiagStmt` holds (the diagonal estimate `rvs_diag_gauss`). -/
theorem rvsDiagStmt_holds : RvsDiagStmt :=
  fun m N h hsym hN => rvs_diag_gauss h (fun x y => hsym x y) hN

end RieszChaos.ProofsB
