module
public import RepulsiveChaos.Stress.Pressure.BudgetT

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

theorem pressure_dimForce_pos (p : StressParams) (hp : p.Valid) (r : ℝ) (hr : 0 < r) :
    0 < dimForce p r :=
  dimForce_pos hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1 hr

theorem pressure_dimForce_core (p : StressParams) (hp : p.Valid) (r : ℝ) (hr : 0 < r) (h : r ≤ 3/4) :
    dimForce p r = p.lam*r^(1-p.sigma) :=
  dimForce_eq_of_le hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hr h

theorem pressure_dimForce_far (p : StressParams) (hp : p.Valid) (r : ℝ) (hr : 1 ≤ r) :
    dimForce p r = p.lam*r^(-2:ℝ) :=
  dimForce_eq_of_one_le hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hr

/-- On `(0,1]` the force is comparable to the power `lam r^(1-σ)` (for a general profile the exact power is only known on `(0,3/4]`). -/
theorem pressure_dimForce_core_le (p : StressParams) (hp : p.Valid) (r : ℝ) (hr : 0 < r) :
    dimForce p r ≤ ProfileFamily.Cg*(p.lam*r^(1-p.sigma)) :=
  dimForce_le_pow hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1.le hr

theorem pressure_dimForce_core_ge (p : StressParams) (hp : p.Valid) (r : ℝ) (hr : 0 < r) (h : r ≤ 1) :
    (ProfileFamily.Cg)⁻¹*(p.lam*r^(1-p.sigma)) ≤ dimForce p r := by
  refine le_trans (le_of_eq ?_) (env_le_dimForce hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1.le hr)
  have he : r ^ (1-p.sigma) ≤ r ^ (-2:ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_ge hr h
    linarith [hp.2.2.2.2.2.2.1]
  rw [min_eq_left he]

theorem pressure_dimForce_core_mono (p : StressParams) (hp : p.Valid) (r u : ℝ)
    (hr : 0 < r) (hru : r ≤ u) (hu : u ≤ 1) :
    dimForce p r ≤ ProfileFamily.Cg^2*dimForce p u := by
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  have h1 := pressure_dimForce_core_le p hp r hr
  have h2 := pressure_dimForce_core_ge p hp u (hr.trans_le hru) hu
  have h3 : r^(1-p.sigma) ≤ u^(1-p.sigma) :=
    Real.rpow_le_rpow hr.le hru (by linarith [hp.2.2.2.2.2.2.1])
  have hl := hp.2.2.2.2.2.2.2.1
  have h4 : p.lam*r^(1-p.sigma) ≤ p.lam*u^(1-p.sigma) := mul_le_mul_of_nonneg_left h3 hl.le
  have h5 : p.lam*u^(1-p.sigma) ≤ ProfileFamily.Cg*dimForce p u := by
    have := mul_le_mul_of_nonneg_left h2 hCg.le
    rwa [← mul_assoc, mul_inv_cancel₀ hCg.ne', one_mul] at this
  calc dimForce p r ≤ ProfileFamily.Cg*(p.lam*r^(1-p.sigma)) := h1
    _ ≤ ProfileFamily.Cg*(ProfileFamily.Cg*dimForce p u) :=
        mul_le_mul_of_nonneg_left (h4.trans h5) hCg.le
    _ = ProfileFamily.Cg^2*dimForce p u := by ring

/-- A logarithmic cap with an arbitrary nonnegative exponent. -/
theorem pressure_dyadic_logCap_general (p : StressParams) (hp : p.Valid) (E : ℝ) (hE : p.D ≤ E) :
    ∃ m : ℕ, 2*(p.N:ℝ)^E ≤ (2:ℝ)^m ∧ (m:ℝ) ≤ (3+2*E)*logScale p.N := by
  let p' : StressParams := {p with D := E}
  have hN : 1 ≤ (p.N:ℝ) := by exact_mod_cast (Nat.le_trans (by decide : 1≤2) hp.1)
  obtain ⟨hN₂,hk,hT,hD,hd,hσ,hσ',hL,hB,hpoly,hsmall⟩ := hp
  have hp' : p'.Valid := by
    refine ⟨hN₂,hk,hT,hD.trans_le hE,hd,hσ,hσ',hL,hB,?_ ,hsmall⟩
    exact hpoly.trans (Real.rpow_le_rpow_of_exponent_le hN hE)
  exact pressure_dyadic_logCap p' hp'

theorem pressure_radius_covered (m : ℕ) (r : ℝ)
    (hr : ((2:ℝ)^m)⁻¹ < r) (hr' : r ≤ (2:ℝ)^m) :
    ∃ q ∈ Finset.univ.product (Finset.range m),
      pressureTransverseRadius q/2 < r ∧ r ≤ pressureTransverseRadius q := by
  have hr0 : 0 < r := (by positivity : 0 < ((2:ℝ)^m)⁻¹).trans hr
  by_cases h : r ≤ 1
  · obtain ⟨j,hj,hj'⟩ := pressure_invDyadic_select r hr0 h
    have hjm : j < m := by
      by_contra! hbad
      have hh := inv_anti₀ (by positivity : 0 < (2:ℝ)^m) (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hbad)
      exact (not_le_of_gt hr) (hj'.trans hh)
    refine ⟨(false,j),?_,?_,?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr hjm⟩
    · simpa [pressureTransverseRadius] using hj
    · simpa [pressureTransverseRadius] using hj'
  · obtain ⟨j,hjm,hj,hj'⟩ := pressure_dyadic_select m r (lt_of_not_ge h) hr'
    refine ⟨(true,j),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr hjm⟩,?_,?_⟩
    · simp [pressureTransverseRadius,pow_succ]; linarith
    · simpa [pressureTransverseRadius] using hj'

noncomputable def pressureForceRatio (sigma : ℝ) : ℝ :=
  (2:ℝ)^(-(1-sigma)/2)

theorem pressure_forceRatio_mem (sigma : ℝ) (hσ : sigma < 1) :
    0 < pressureForceRatio sigma ∧ pressureForceRatio sigma < 1 := by
  unfold pressureForceRatio
  refine ⟨by positivity,?_⟩
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (by linarith : -(1-sigma)/2 < 0)
  simpa using h

theorem pressure_sqrt_force_small (p : StressParams) (hp : p.Valid) (j : ℕ) :
    Real.sqrt (dimForce p ((2:ℝ)^j)⁻¹) =
      Real.sqrt p.lam*(pressureForceRatio p.sigma)^j := by
  have hL := hp.2.2.2.2.2.2.2.1
  have hU : 0 < ((2:ℝ)^j)⁻¹ := by positivity
  have hU' : ((2:ℝ)^j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  rw [show dimForce p ((2:ℝ)^j)⁻¹ = p.lam*(((2:ℝ)^j)⁻¹)^(1-p.sigma) from by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [pressure_dimForce_far p hp 1 le_rfl]
    · exact pressure_dimForce_core p hp _ hU (by
        calc ((2:ℝ)^j)⁻¹ ≤ ((2:ℝ)^1)⁻¹ := inv_anti₀ (by norm_num) (pow_le_pow_right₀ (by norm_num) hj)
          _ ≤ 3/4 := by norm_num),Real.sqrt_mul hL.le]
  congr 1
  unfold pressureForceRatio
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hU.le,Real.inv_rpow (by positivity : 0 ≤ (2:ℝ)^j),← Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^j),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  congr 1
  ring

theorem pressure_sqrt_force_large (p : StressParams) (hp : p.Valid) (j : ℕ) :
    Real.sqrt (dimForce p ((2:ℝ)^(j+1))) = Real.sqrt p.lam*((2:ℝ)^(j+1))⁻¹ := by
  have hL := hp.2.2.2.2.2.2.2.1
  have hU : 1 ≤ (2:ℝ)^(j+1) := one_le_pow₀ (by norm_num)
  rw [pressure_dimForce_far p hp _ hU,Real.sqrt_mul hL.le,Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^(j+1)),
    Real.rpow_two,← inv_pow,Real.sqrt_sq (by positivity)]

theorem pressure_sqrt_force_sum (p : StressParams) (hp : p.Valid) (m : ℕ) :
    (∑ q ∈ Finset.univ.product (Finset.range m), Real.sqrt (dimForce p (pressureTransverseRadius q))) ≤
      ((1-pressureForceRatio p.sigma)⁻¹+2)*Real.sqrt p.lam := by
  let ρ := pressureForceRatio p.sigma
  have hρ := pressure_forceRatio_mem p.sigma hp.2.2.2.2.2.2.1
  have hs : Summable (fun j : ℕ => ρ^j) :=
    summable_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs,abs_of_pos hρ.1]; exact hρ.2)
  have ht : (∑ j ∈ Finset.range m, ρ^j) ≤ (1-ρ)⁻¹ := by
    rw [← tsum_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs,abs_of_pos hρ.1]; exact hρ.2)]
    exact hs.sum_le_tsum _ (fun _ _ => pow_nonneg hρ.1.le _)
  have hlarge : (∑ j ∈ Finset.range m, ((2:ℝ)^(j+1))⁻¹) ≤ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range m, ((2:ℝ)^j)⁻¹ := by
        apply Finset.sum_le_sum
        intro j _
        apply inv_anti₀ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
      _ ≤ _ := pressure_geo_sum m
  change (∑ q ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range m, Real.sqrt (dimForce p (pressureTransverseRadius q))) ≤ _
  rw [Finset.sum_product]
  have he : (Finset.univ : Finset Bool) = {false,true} := by decide
  rw [he,Finset.sum_insert (by decide : false ∉ ({true}:Finset Bool)),Finset.sum_singleton]
  simp only [pressureTransverseRadius,Bool.false_eq_true,if_false,if_true,pressure_sqrt_force_small p hp,pressure_sqrt_force_large p hp,← Finset.mul_sum]
  change Real.sqrt p.lam*(∑ j ∈ Finset.range m, ρ^j) +
      Real.sqrt p.lam*(∑ j ∈ Finset.range m, ((2:ℝ)^(j+1))⁻¹) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg p.lam),
    mul_le_mul_of_nonneg_left hlarge (Real.sqrt_nonneg p.lam)]

theorem pressure_k_lam_le_one (p : StressParams) (hp : p.Valid) :
    (p.k:ℝ)*p.lam ≤ 1 := by
  have hn : (1:ℝ) ≤ p.N := by exact_mod_cast (Nat.le_trans (by decide : 1≤2) hp.1)
  have hh : (p.N:ℝ)^(-p.delta) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1) hn (by linarith [hp.2.2.2.2.1])
  exact hp.2.2.2.2.2.2.2.2.2.2.trans hh

theorem pressure_lam_le_one (p : StressParams) (hp : p.Valid) : p.lam ≤ 1 := by
  have hk : (1:ℝ) ≤ p.k := by exact_mod_cast hp.2.1
  exact (by simpa using mul_le_mul_of_nonneg_right hk hp.2.2.2.2.2.2.2.1.le :
    p.lam ≤ (p.k:ℝ)*p.lam).trans (pressure_k_lam_le_one p hp)

theorem pressure_tiny_tail_le_one (p : StressParams) (hp : p.Valid) (E : ℝ) (m : ℕ)
    (hE : 4*p.D ≤ E*(1-p.sigma)) (hm : (p.N:ℝ)^E ≤ (2:ℝ)^m) :
    (p.k:ℝ)^3*p.T*p.lam*(((2:ℝ)^m)⁻¹)^(1-p.sigma) ≤ 1 := by
  have hn : (1:ℝ) ≤ p.N := by exact_mod_cast (Nat.le_trans (by decide : 1≤2) hp.1)
  have hn0 : (0:ℝ)<p.N := by linarith
  have h0 : 0 ≤ 1-p.sigma := by linarith [hp.2.2.2.2.2.2.1]
  have hk : 0 ≤ (p.k:ℝ) := by positivity
  have ht := hp.2.2.1
  have hL := hp.2.2.2.2.2.2.2.1
  have hpoly := hp.2.2.2.2.2.2.2.2.2.1
  have hkT : (p.k:ℝ)^3*p.T ≤ (p.N:ℝ)^(4*p.D) := by
    have h₁ : (p.k:ℝ) ≤ (p.N:ℝ)^p.D := by linarith
    have h₂ : p.T ≤ (p.N:ℝ)^p.D := by linarith
    calc
      _ ≤ ((p.N:ℝ)^p.D)^3*(p.N:ℝ)^p.D :=
        mul_le_mul (pow_le_pow_left₀ hk h₁ 3) h₂ ht (by positivity)
      _ = ((p.N:ℝ)^p.D)^4 := by ring
      _ = _ := by rw [← Real.rpow_mul_natCast hn0.le]; congr 1; ring
  have hsmall : (((2:ℝ)^m)⁻¹)^(1-p.sigma) ≤ (p.N:ℝ)^(-4*p.D) := by
    calc
      _ ≤ (((p.N:ℝ)^E)⁻¹)^(1-p.sigma) :=
        Real.rpow_le_rpow (by positivity) (inv_anti₀ (by positivity) hm) h0
      _ = (p.N:ℝ)^(-E*(1-p.sigma)) := by
        rw [← Real.rpow_neg hn0.le,← Real.rpow_mul hn0.le]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  calc
    _ ≤ (p.N:ℝ)^(4*p.D)*1*(p.N:ℝ)^(-4*p.D) :=
      mul_le_mul (mul_le_mul hkT (pressure_lam_le_one p hp) hL.le (by positivity))
        hsmall (by positivity) (by positivity)
    _ = 1 := by rw [mul_one,← Real.rpow_add hn0]; simp

end RepulsiveChaos
