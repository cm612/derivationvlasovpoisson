module

public import RieszChaos.ProofsB.VarSup.CylinderData
public import RieszChaos.Main.FieldPath

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace RieszChaos.ProofsB

/-- A smooth bounded centred spatial test gives a time-independent process test. -/
noncomputable def varSupProcessTest {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (a : VarSupTest (vlasovMeasure f 0)) : ProcessTest f T := by
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  have hzero (t : ℝ) : timeDerivOn T (fun _ => a.g) t = fun _ => 0 := by
    funext z
    simp [timeDerivOn]
  refine {
    toFun := fun _ => a.g
    toLp := fun _ => a.x
    ae_eq_toLp := fun _ _ => MemLp.coeFn_toLp a.mem
    zero_average := ?_
    contDiff := (a.smooth.comp contDiff_snd).contDiffOn
    bound_value := by
      obtain ⟨C, hC, hb⟩ := a.bound
      exact ⟨C, hC, fun _ _ z => (hb z).1⟩
    bound_spatial_deriv := by
      obtain ⟨C, hC, hb⟩ := a.bound
      exact ⟨C, hC, fun _ _ z => (hb z).2⟩
    contDiff_time_deriv := ?_
    bound_time_deriv := ⟨0, le_rfl, by simp [hzero]⟩
    bound_time_deriv_spatial := ⟨0, le_rfl, by simp [hzero]⟩ }
  · intro t ht
    rw [integralCLM₂_apply, VarSupTest.x, integral_congr_ae (MemLp.coeFn_toLp a.mem)]
    exact a.mean
  · intro t ht
    rw [hzero]
    exact contDiff_const

/-- The Euclidean vector of process field values equals the cylinder sample. -/
theorem varSup_cylinder_sample {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (t : processTimeInterval T) {n : ℕ} (z : Config n) :
    WithLp.toLp 2 (fun i => processFieldAt P.D (P.S n) t ((varSupProcessTest hf (a i)).toFun t) z) =
      P.sample a t z := by
  have hnorm : (n : ℝ) ^ (-(2 : ℝ)⁻¹) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), Real.sqrt_eq_rpow, one_div]
  apply (WithLp.equiv 2 (Fin d → ℝ)).injective
  funext i
  simp [processFieldAt, pulledBackEmpiricalField_eq_sum, varSupProcessTest, hnorm,
    VarSupExperiment.sample, varSupVec, WithLp.equiv, Finset.sum_apply, smul_eq_mul]

/-- The Euclidean vector of adjoint-propagated Gaussian tests equals the
cylinder field. -/
theorem varSup_cylinder_field {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (t : processTimeInterval T) (z : P.W.Ω) :
    WithLp.toLp 2 (fun i => P.W.W (adjointTestClass P.D (varSupProcessTest hf (a i)) t) z) =
      P.field a t z := by
  rfl

end RieszChaos.ProofsB
