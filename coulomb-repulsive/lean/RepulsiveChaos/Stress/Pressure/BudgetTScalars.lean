module
public import RepulsiveChaos.Stress.Pressure.TransverseActual

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

theorem pressure_force_shell_upper (p : StressParams) (hp : p.Valid) (u r : ℝ)
    (hu : 0 < u) (hr : u/2 < r) (hru : r ≤ u) : dimForce p r ≤ 4*ProfileFamily.Cg^2*dimForce p u := by
  have hr0 : 0 < r := by linarith
  have he : 0 ≤ 1-p.sigma := by linarith [hp.2.2.2.2.2.2.1]
  have hL := hp.2.2.2.2.2.2.2.1
  have h₁ : r^(1-p.sigma) ≤ 4*u^(1-p.sigma) :=
    (Real.rpow_le_rpow hr0.le hru he).trans (by
      have h : 0 ≤ u^(1-p.sigma) := by positivity
      linarith)
  have h₂ : r^(-2:ℝ) ≤ 4*u^(-2:ℝ) := by
    calc
      _ ≤ (u/2)^(-2:ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) hr.le (by norm_num)
      _ = _ := by
        rw [Real.rpow_neg (by positivity : 0 ≤ u/2),Real.rpow_neg hu.le,Real.rpow_two,Real.rpow_two]
        field_simp
        <;> ring
  have hmin : min (r^(1-p.sigma)) (r^(-2:ℝ)) ≤ 4*min (u^(1-p.sigma)) (u^(-2:ℝ)) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    exact le_min ((min_le_left _ _).trans h₁) ((min_le_right _ _).trans h₂)
  have hσ0 := hp.2.2.2.2.2.1
  have hσ1 := hp.2.2.2.2.2.2.1
  have k1 := dimForce_le_env hσ0 hσ1 hL.le hr0
  have k2 := env_le_dimForce hσ0 hσ1 hL.le hu
  have hC : 1 ≤ ProfileFamily.Cg := ProfileFamily.one_le
  have hCp : 0 < ProfileFamily.Cg := by linarith
  have k3 : p.lam * min (u ^ (1 - p.sigma)) (u ^ (-2 : ℝ)) ≤ ProfileFamily.Cg * dimForce p u := by
    have := mul_le_mul_of_nonneg_left k2 hCp.le
    rwa [← mul_assoc, mul_inv_cancel₀ hCp.ne', one_mul] at this
  have k4 := mul_le_mul_of_nonneg_left hmin hL.le
  calc dimForce p r ≤ ProfileFamily.Cg * (p.lam * min (r ^ (1 - p.sigma)) (r ^ (-2 : ℝ))) := k1
    _ ≤ ProfileFamily.Cg * (4 * (p.lam * min (u ^ (1 - p.sigma)) (u ^ (-2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (by linarith) hCp.le
    _ ≤ ProfileFamily.Cg * (4 * (ProfileFamily.Cg * dimForce p u)) :=
        mul_le_mul_of_nonneg_left (by linarith) hCp.le
    _ = _ := by ring

theorem pressure_force_transverse_ratio (p : StressParams) (hp : p.Valid) (u r : ℝ)
    (hu : 0 < u) (hr : u/2 < r) (hru : r ≤ u) :
    dimForce p r ≤ 3*ProfileFamily.Cg*Real.sqrt (dimForce p u/u)*Real.sqrt (dimStress p r) := by
  have hr0 : 0 < r := by linarith
  have hf := pressure_dimForce_nonneg p hp r hr0.le
  have hfu := pressure_dimForce_nonneg p hp u hu.le
  have hS : 0 ≤ dimStress p r := mul_nonneg hr0.le hf
  have hd := div_nonneg hfu hu.le
  have hC : 1 ≤ ProfileFamily.Cg := ProfileFamily.one_le
  apply (sq_le_sq₀ hf (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hd,Real.sq_sqrt hS]
  have hs := pressure_force_shell_upper p hp u r hu hr hru
  have h₂ : dimForce p u ≤ 2*(dimForce p u/u)*r := by
    have h := mul_le_mul_of_nonneg_left (show u ≤ 2*r by linarith) hd
    have h₁ : dimForce p u/u*u = dimForce p u := by field_simp
    linarith
  have h₃ : dimForce p r ≤ 8*ProfileFamily.Cg^2*(dimForce p u/u)*r := by
    nlinarith [mul_nonneg hd hr0.le, sq_nonneg ProfileFamily.Cg]
  unfold dimStress
  nlinarith [mul_le_mul_of_nonneg_right h₃ hf, sq_nonneg ProfileFamily.Cg]

theorem pressure_sqrt_stress_identity (p : StressParams) (hp : p.Valid) (u : ℝ) (hu : 0 < u) :
    Real.sqrt (dimForce p u/u)*u = Real.sqrt (u*dimForce p u) := by
  have hF := pressure_dimForce_nonneg p hp u hu.le
  have h : (Real.sqrt (dimForce p u/u)*u)^2 = (Real.sqrt (u*dimForce p u))^2 := by
    rw [mul_pow,Real.sq_sqrt (div_nonneg hF hu.le),Real.sq_sqrt (mul_nonneg hu.le hF)]
    field_simp
    <;> ring
  exact le_antisymm ((sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp h.le)
    ((sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp h.ge)

theorem pressure_invDyadic_select (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ j : ℕ, ((2:ℝ)^j)⁻¹/2 < r ∧ r ≤ ((2:ℝ)^j)⁻¹ := by
  have hx : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr'
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt r⁻¹ (by norm_num : (1:ℝ)<2)
  have haux (m : ℕ) (hm : r⁻¹ < (2:ℝ)^m) : ∃ j < m, (2:ℝ)^j ≤ r⁻¹ ∧ r⁻¹ < 2^(j+1) := by
    induction m with
    | zero => simp at hm; linarith
    | succ m ih =>
      by_cases hh : r⁻¹ < (2:ℝ)^m
      · obtain ⟨j,hj,h₁,h₂⟩ := ih hh
        exact ⟨j,Nat.lt_succ_of_lt hj,h₁,h₂⟩
      · exact ⟨m,Nat.lt_succ_self _,le_of_not_gt hh,hm⟩
  obtain ⟨j,_,h₁,h₂⟩ := haux m hm
  refine ⟨j,?_,?_⟩
  · have h := inv_lt_inv₀ (by positivity : 0 < (2:ℝ)^(j+1)) (inv_pos.mpr hr)
    have hh := h.mpr h₂
    rw [inv_inv,pow_succ,mul_inv_rev] at hh
    simpa [div_eq_mul_inv,mul_comm] using hh
  · have h := inv_anti₀ (by positivity : 0 < (2:ℝ)^j) h₁
    simpa using h

theorem pressure_sqrt_dyad_bound (j : ℕ) :
    Real.sqrt (((2:ℝ)^j)⁻¹) ≤ (3/4:ℝ)^j := by
  rw [← inv_pow]
  have h : Real.sqrt ((2:ℝ)⁻¹) ≤ 3/4 := by
    apply (Real.sqrt_le_iff).2
    norm_num
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,Real.sqrt_mul (by positivity),pow_succ]
    exact mul_le_mul ih h (Real.sqrt_nonneg _) (by positivity)

theorem pressure_sqrt_stress_small (p : StressParams) (hp : p.Valid) (j : ℕ) :
    Real.sqrt (((2:ℝ)^j)⁻¹*dimForce p ((2:ℝ)^j)⁻¹) ≤ Real.sqrt (ProfileFamily.Cg*p.lam)*(3/4:ℝ)^j := by
  have h := pressure_dimForce_le_lam p hp (((2:ℝ)^j)⁻¹) (by positivity)
  calc
    _ ≤ Real.sqrt (((2:ℝ)^j)⁻¹*(ProfileFamily.Cg*p.lam)) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by positivity))
    _ = Real.sqrt (ProfileFamily.Cg*p.lam) * Real.sqrt (((2:ℝ)^j)⁻¹) := by rw [Real.sqrt_mul (by positivity : 0 ≤ ((2:ℝ)^j)⁻¹),mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pressure_sqrt_dyad_bound j) (Real.sqrt_nonneg _)

theorem pressure_sqrt_stress_large (p : StressParams) (hp : p.Valid) (j : ℕ) :
    Real.sqrt ((2:ℝ)^(j+1)*dimForce p ((2:ℝ)^(j+1))) ≤ Real.sqrt (ProfileFamily.Cg*p.lam)*(3/4:ℝ)^j := by
  let u : ℝ := 2^(j+1)
  have hU : 0 < u := by positivity
  have hL := hp.2.2.2.2.2.2.2.1
  have hF : dimForce p u ≤ ProfileFamily.Cg*(p.lam*u^(-2:ℝ)) :=
    dimForce_le_inv_sq hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hL.le hU
  rw [Real.rpow_neg hU.le,Real.rpow_two,← inv_pow] at hF
  have hh : u*dimForce p u ≤ (ProfileFamily.Cg*p.lam)*u⁻¹ := by
    have h := mul_le_mul_of_nonneg_left hF hU.le
    have he : u*(ProfileFamily.Cg*(p.lam*u⁻¹^2)) = (ProfileFamily.Cg*p.lam)*u⁻¹ := by field_simp
    rwa [he] at h
  change Real.sqrt (u*dimForce p u) ≤ _
  calc
    _ ≤ Real.sqrt ((ProfileFamily.Cg*p.lam)*u⁻¹) := Real.sqrt_le_sqrt hh
    _ = Real.sqrt (ProfileFamily.Cg*p.lam)*Real.sqrt u⁻¹ := Real.sqrt_mul (mul_nonneg (zero_le_one.trans ProfileFamily.one_le) hL.le) _
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      apply le_trans (Real.sqrt_le_sqrt ?_) (pressure_sqrt_dyad_bound j)
      apply inv_anti₀ (by positivity)
      unfold u
      rw [pow_succ]
      have h : 0 ≤ (2:ℝ)^j := by positivity
      linarith) (Real.sqrt_nonneg _)

end RepulsiveChaos
