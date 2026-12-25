module
public import RepulsiveChaos.Stress.Rest.Removable.RemovedValue
public import RepulsiveChaos.Stress.Rest.Removable.Packing

/-! # Removable work: velocity gradient of the nominal majorant (blueprint `R5`).

For `0 ≤ t ≤ Tn` the velocity map `u ↦ positiveBump (freeCoordinate Tn t (x, u) - c)` has derivative
`fderiv positiveBump (…) ∘ Mt` with `‖Mt e‖ ≤ ‖e‖`, so `|∇ · e| ≤ 2 · positiveBump · ‖e‖`. Summing over the bumps and
using the bump packing bound gives `‖velGrad (nominalRemovableMajorant Tn b) t z‖ ≤ 2 Cpk`. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- Velocity-direction map of the free coordinate. -/
noncomputable def velMt (Tn t : ℝ) : Pos →L[ℝ] Phase :=
  ((-(Tn⁻¹ * t)) • ContinuousLinearMap.id ℝ Pos).prod (ContinuousLinearMap.id ℝ Pos)

theorem bump_vel_fderiv_eq (Tn t : ℝ) (c : Phase) (x v e : Pos) :
    fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (x, u) - c)) v e =
      fderiv ℝ positiveBump (freeCoordinate Tn t (x, v) - c) (velMt Tn t e) := by
  have hL : (fun u : Pos => freeCoordinate Tn t (x, u) - c) =
      fun u => (Tn⁻¹ • x - c.1, -c.2) + velMt Tn t u := by
    funext u
    ext
    · simp [freeCoordinate, velMt, smul_sub, smul_smul]
      module
    · simp [freeCoordinate, velMt]
      abel
  have hLd : HasFDerivAt (fun u : Pos => freeCoordinate Tn t (x, u) - c) (velMt Tn t) v := by
    rw [hL]
    exact (velMt Tn t).hasFDerivAt.const_add _
  have hLc : HasFDerivAt (fun u : Pos => positiveBump (freeCoordinate Tn t (x, u) - c))
      ((fderiv ℝ positiveBump (freeCoordinate Tn t (x, v) - c)).comp (velMt Tn t)) v :=
    (positiveBump_contDiff.differentiable (by norm_num) _).hasFDerivAt.comp v hLd
  rw [hLc.fderiv, ContinuousLinearMap.comp_apply]

/-- Each bump contributes at most `2 · positiveBump` to the velocity derivative when `0 ≤ t ≤ Tn`. -/
theorem bump_vel_fderiv_le (Tn t : ℝ) (hTn : 0 < Tn) (ht0 : 0 ≤ t) (htT : t ≤ Tn) (c : Phase) (x v e : Pos) :
    |fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (x, u) - c)) v e| ≤
      2 * positiveBump (freeCoordinate Tn t (x, v) - c) * ‖e‖ := by
  rw [bump_vel_fderiv_eq]
  refine (positiveBump_fderiv_le _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by linarith [positiveBump_nonneg' (freeCoordinate Tn t (x, v) - c)])
  -- `‖velMt Tn t e‖ ≤ ‖e‖`
  have hTi : |Tn⁻¹ * t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hTn.le) ht0), inv_mul_eq_div, div_le_one hTn]
    exact htT
  have hnorm : ‖velMt Tn t e‖ = max (|Tn⁻¹ * t| * ‖e‖) ‖e‖ := by
    rw [velMt, Prod.norm_def]
    simp [norm_smul, Real.norm_eq_abs]
  rw [hnorm]
  exact max_le (by nlinarith [norm_nonneg e, abs_nonneg (Tn⁻¹ * t)]) le_rfl

/-- Evaluation of a finite sum of continuous linear functionals. -/
theorem clm_sum_apply_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (L : ι → Pos →L[ℝ] ℝ) (e : Pos) :
    (∑ i ∈ s, L i) e = ∑ i ∈ s, L i e := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [Finset.sum_insert hj, ih]

/-- The velocity derivative of the nominal majorant is the sum of the bumps active at time `t`. -/
theorem nominal_fderiv_eq (Tn t : ℝ) (b : RemovableBumps) (z1 z2 e : Pos) :
    fderiv ℝ (fun v : Pos => nominalRemovableMajorant Tn b (t, (z1, v))) z2 e =
      ∑ α, if t < b.removal α then
        fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (z1, u) - b.center α)) z2 e else 0 := by
  have hd : ∀ α ∈ (Finset.univ : Finset (Fin b.m)), DifferentiableAt ℝ
      (fun v : Pos => if t < b.removal α then positiveBump (freeCoordinate Tn t (z1, v) - b.center α) else 0) z2 := by
    intro α _
    by_cases h : t < b.removal α
    · simp only [h, ite_true]
      have hL : Differentiable ℝ (fun v : Pos => freeCoordinate Tn t (z1, v) - b.center α) := by
        unfold freeCoordinate
        fun_prop
      exact (positiveBump_contDiff.differentiable (by norm_num) _).comp z2 (hL z2)
    · simp only [h, ite_false]
      exact differentiableAt_const _
  have hfun : (fun v : Pos => nominalRemovableMajorant Tn b (t, (z1, v))) =
      fun v => ∑ α, (if t < b.removal α then positiveBump (freeCoordinate Tn t (z1, v) - b.center α) else 0) :=
    rfl
  rw [hfun, fderiv_fun_sum hd]
  rw [clm_sum_apply_real]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  by_cases h : t < b.removal α
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    simp

/-- Pointwise bound of the velocity derivative of the nominal majorant by the bump packing constant. -/
theorem nominal_fderiv_le (Tn t : ℝ) (hTn : 0 < Tn) (ht0 : 0 ≤ t) (htT : t ≤ Tn)
    (b : RemovableBumps) (hsep : ∀ i j, i ≠ j → 1 ≤ phaseEuclideanNorm (b.center i - b.center j))
    (Cpk : ℝ) (hpk : ∀ z : Phase, ∑ α, positiveBump (z - b.center α) ≤ Cpk)
    (z1 z2 e : Pos) :
    |fderiv ℝ (fun v : Pos => nominalRemovableMajorant Tn b (t, (z1, v))) z2 e| ≤
      2 * Cpk * ‖e‖ := by
  rw [nominal_fderiv_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ α : Fin b.m, |(if t < b.removal α then
      fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (z1, u) - b.center α)) z2 e else 0)| ≤
      2 * ‖e‖ * positiveBump (freeCoordinate Tn t (z1, z2) - b.center α) := by
    intro α
    by_cases h : t < b.removal α
    · simp only [h, ite_true]
      have := bump_vel_fderiv_le Tn t hTn ht0 htT (b.center α) z1 z2 e
      linarith
    · simp only [h, if_false, abs_zero]
      have := positiveBump_nonneg' (freeCoordinate Tn t (z1, z2) - b.center α)
      have := norm_nonneg e
      positivity
  calc ∑ α, |(if t < b.removal α then
        fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (z1, u) - b.center α)) z2 e else 0)|
      ≤ ∑ α : Fin b.m, 2 * ‖e‖ * positiveBump (freeCoordinate Tn t (z1, z2) - b.center α) :=
        Finset.sum_le_sum (fun α _ => hterm α)
    _ = 2 * ‖e‖ * ∑ α : Fin b.m, positiveBump (freeCoordinate Tn t (z1, z2) - b.center α) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * ‖e‖ * Cpk := mul_le_mul_of_nonneg_left (hpk _) (by positivity)
    _ = 2 * Cpk * ‖e‖ := by ring

/-- Uniform bound on the velocity gradient of the nominal majorant. -/
theorem nominal_velGrad_norm_le (Tn t : ℝ) (hTn : 0 < Tn) (ht0 : 0 ≤ t) (htT : t ≤ Tn)
    (b : RemovableBumps) (hsep : ∀ i j, i ≠ j → 1 ≤ phaseEuclideanNorm (b.center i - b.center j))
    (Cpk : ℝ) (hpk : ∀ z : Phase, ∑ α, positiveBump (z - b.center α) ≤ Cpk) (hC : 0 ≤ Cpk)
    (z : Phase) :
    ‖velGrad (nominalRemovableMajorant Tn b) t z‖ ≤ 2 * Cpk := by
  have key : ∀ e : Pos, |inner ℝ (velGrad (nominalRemovableMajorant Tn b) t z) e| ≤ 2 * Cpk * ‖e‖ := by
    intro e
    have h1 : inner ℝ (velGrad (nominalRemovableMajorant Tn b) t z) e =
        fderiv ℝ (fun v : Pos => nominalRemovableMajorant Tn b (t, (z.1, v))) z.2 e := inner_gradient_left
    rw [h1]
    exact nominal_fderiv_le Tn t hTn ht0 htT b hsep Cpk hpk z.1 z.2 e
  have h2 := key (velGrad (nominalRemovableMajorant Tn b) t z)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)] at h2
  nlinarith [norm_nonneg (velGrad (nominalRemovableMajorant Tn b) t z)]

end RepulsiveChaos
end
