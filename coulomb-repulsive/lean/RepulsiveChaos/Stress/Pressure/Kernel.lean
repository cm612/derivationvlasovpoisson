module
public import RepulsiveChaos.Stress.Pressure.Defs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Metric
open scoped ENNReal

theorem pressure_PSD_zero {d : ℕ} : PSD (0 : Matrix (Fin d) (Fin d) ℝ) := by
  constructor <;> simp

theorem pressure_PSD_add {d : ℕ} {M A : Matrix (Fin d) (Fin d) ℝ}
    (hM : PSD M) (hA : PSD A) : PSD (M+A) := by
  constructor
  · intro i j
    simp [hM.1 i j, hA.1 i j]
  · intro x
    simpa only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib] using
      add_nonneg (hM.2 x) (hA.2 x)

theorem pressure_PSD_smul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : PSD M) {c : ℝ} (hc : 0 ≤ c) : PSD (c • M) := by
  constructor
  · intro i j
    simp [hM.1 i j]
  · intro x
    convert mul_nonneg hc (hM.2 x) using 1
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem pressure_PSD_sum {d : ℕ} {ι : Type*} (S : Finset ι)
    (M : ι → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ i ∈ S, PSD (M i)) :
    PSD (∑ i ∈ S, M i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (pressure_PSD_zero (d:=d))
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact pressure_PSD_add (hM _ (Finset.mem_insert_self _ _))
      (ih fun j hj => hM j (Finset.mem_insert_of_mem hj))

theorem pressure_PSD_outer {d : ℕ} (v : Space d) : PSD (outerMatrix v) := by
  constructor
  · intro i j
    simp [outerMatrix, mul_comm]
  · intro x
    have h : (∑ i, ∑ j, x i * outerMatrix v i j * x j) =
        (∑ i, x i * v i)^2 := by
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [outerMatrix]
      ring
    rw [h]
    positivity

theorem pressure_switch_bounds (x : ℝ) :
    0 ≤ smoothSwitch x ∧ smoothSwitch x ≤ 1 := by
  rw [smoothSwitch_eq_smoothTransition]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem pressure_bump_nonneg {d : ℕ} (R : ℝ) (x : Space d) :
    0 ≤ spatialBump R x :=
  sub_nonneg.mpr (pressure_switch_bounds _).2

theorem pressure_kernel_nonneg {d : ℕ} (R : ℝ) (x : Space d) :
    0 ≤ spatialKernel R x :=
  div_nonneg (pressure_bump_nonneg R x) (integral_nonneg (pressure_bump_nonneg R))

theorem pressure_bump_continuous {d : ℕ} (R : ℝ) :
    Continuous (spatialBump (d:=d) R) := by
  unfold spatialBump
  simp only [smoothSwitch_eq_smoothTransition]
  exact continuous_const.sub (Real.smoothTransition.continuous.comp
    ((continuous_norm.div_const R).sub continuous_const))

theorem pressure_bump_one {d : ℕ} {R : ℝ} (hR : 0 < R) {x : Space d}
    (hx : ‖x‖ ≤ 4*R) : spatialBump R x = 1 := by
  unfold spatialBump
  rw [smoothSwitch_eq_smoothTransition, Real.smoothTransition.zero_of_nonpos]
  · ring
  · exact sub_nonpos.mpr ((div_le_iff₀ hR).2 hx)

theorem pressure_bump_zero {d : ℕ} {R : ℝ} (hR : 0 < R) {x : Space d}
    (hx : 5*R ≤ ‖x‖) : spatialBump R x = 0 := by
  unfold spatialBump
  rw [smoothSwitch_eq_smoothTransition, Real.smoothTransition.one_of_one_le]
  · ring
  · have h := (le_div_iff₀ hR).2 hx
    linarith

theorem pressure_bump_compact {d : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (spatialBump (d:=d) R) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space d) (5*R))
  intro x hx
  apply pressure_bump_zero hR
  exact le_of_lt (not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hx))

theorem pressure_bump_integrable {d : ℕ} {R : ℝ} (hR : 0 < R) :
    Integrable (spatialBump (d:=d) R) :=
  (pressure_bump_continuous R).integrable_of_hasCompactSupport (pressure_bump_compact hR)

theorem pressure_bump_integral_pos {d : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < ∫ y : Space d, spatialBump R y := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : Space d))
    (pressure_bump_continuous R) (pressure_bump_integrable hR)
    (pressure_bump_nonneg R)
  rw [pressure_bump_one hR (by simp; positivity)]
  norm_num

theorem pressure_kernel_continuous {d : ℕ} (R : ℝ) :
    Continuous (spatialKernel (d:=d) R) :=
  (pressure_bump_continuous R).div_const _

theorem pressure_kernel_compact {d : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (spatialKernel (d:=d) R) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space d) (5*R))
  intro x hx
  unfold spatialKernel
  rw [pressure_bump_zero hR
    (le_of_lt (not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hx))), zero_div]

theorem pressure_kernel_integrable {d : ℕ} {R : ℝ} (hR : 0 < R) :
    Integrable (spatialKernel (d:=d) R) :=
  (pressure_kernel_continuous R).integrable_of_hasCompactSupport (pressure_kernel_compact hR)

theorem pressure_kernel_mass {d : ℕ} {R : ℝ} (hR : 0 < R) :
    ∫ y : Space d, spatialKernel R y = 1 := by
  unfold spatialKernel
  rw [integral_div, div_self (pressure_bump_integral_pos (d:=d) hR).ne']

theorem pressure_scaledStress_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (H τ : ℝ) (i j : Fin n) : 0 ≤ scaledStress p a H τ i j := by
  have hl := hp.2.2.2.2.2.2.2.1
  unfold scaledStress scaledForce scaledR relR
  exact mul_nonneg (norm_nonneg _) (div_nonneg (dimForce_nonneg hl.le (norm_nonneg _)) (sq_nonneg _))

theorem pressure_projectedStress_PSD {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (hp : p.Valid) (P : CoordinateProj d) (H s R : ℝ) (b : Frame)
    (z : Space (d+1)) : PSD (projectedStress p a P H s R b z) := by
  classical
  unfold projectedStress
  dsimp only
  split
  · apply pressure_PSD_add
    · apply pressure_PSD_sum
      intro i _
      apply pressure_PSD_smul (pressure_PSD_outer _)
      exact mul_nonneg (Real.exp_nonneg _) (pressure_kernel_nonneg _ _)
    · apply pressure_PSD_sum
      intro i _
      apply pressure_PSD_sum
      intro j _
      apply pressure_PSD_smul (pressure_PSD_outer _)
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (pressure_switch_bounds _).2)
        (pressure_scaledStress_nonneg p a hp H _ i j))
        (integral_nonneg fun u => mul_nonneg (Real.exp_nonneg _) (pressure_kernel_nonneg _ _))
  · exact pressure_PSD_zero

end RepulsiveChaos
