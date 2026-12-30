module

public import RieszChaos.ProofsB.VarSup.ProcessCriteria
public import RieszChaos.ProofsB.VarSup.ProjectionFlow

/-! # Measurability of the particle path and the initial adjoint sum (TeX 196–209) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

/-- Identification of a continuous path by its pointwise formula off
the null set of collisions, and by the prescribed default on that set. -/
def VarSupProcessSample (P : VarSupExperiment hf) (φ : Fin m → ProcessTest f T)
    (X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)) : Prop :=
  ∀ n z, (IsCollisionFree z → ∀ t : processTimeInterval T,
    X n z t = ((fun i => processFieldAt P.D (P.S n) t ((φ i).toFun t) z),
      processLambdaAt (P.S n) f t z)) ∧ (z ∈ collisionSet n → X n z = 0)

theorem varSup_process_measurable (P : VarSupExperiment hf) {φ : Fin m → ProcessTest f T}
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hX : VarSupProcessSample P φ X) (n : ℕ) : Measurable (X n) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let a (z : Config n) := ((fun i => processFieldAt P.D (P.S n) t ((φ i).toFun t) z),
      processLambdaAt (P.S n) f t z)
  have heq : (fun z => X n z t) = (collisionSet n)ᶜ.indicator a := by
    funext z
    by_cases h : z ∈ collisionSet n
    · simp [(hX n z).2 h,h]
    rw [indicator_of_mem (show z ∈ (collisionSet n)ᶜ from h)]
    exact (hX n z).1 ((isCollisionFree_iff_not_mem_collisionSet z).mpr h) t
  rw [heq]
  have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  apply Measurable.indicator _ (measurableSet_collisionSet n).compl
  apply Measurable.prodMk _ (varSup_projection_log hf (P.hS n) ht)
  apply measurable_pi_iff.mpr
  intro i
  have hm : Continuous ((φ i).toFun t) :=
    (φ i).contDiff.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨t.2,mem_univ _⟩)
  have hb := (P.D.frame.pushes_measure_backward t ht).measurable
  apply Measurable.const_mul
  exact Finset.measurable_sum _ fun j _ => hm.measurable.comp
    (hb.comp ((measurable_pi_apply j).comp (P.hS n |>.measurable t)))

theorem varSup_process_initial (P : VarSupExperiment hf) {φ : ProcessTest f T}
    (ψ : AdjointRepresentative P.D φ) {n : ℕ} (z : Config n) (t : processTimeInterval T) :
    pulledBackEmpiricalField (backwardCharacteristic P.D.Φ) 0 (ψ.ψ t) z =
      varSupAdjointSample ψ z t := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl,by linarith [hf.hT]⟩
  rw [pulledBackEmpiricalField_eq_sum, Real.rpow_neg (Nat.cast_nonneg _)]
  simp only [backwardCharacteristic,P.D.frame.characteristics.identity 0 h0,
    varSupAdjointSample, Real.sqrt_eq_rpow]

end RieszChaos.ProofsB
