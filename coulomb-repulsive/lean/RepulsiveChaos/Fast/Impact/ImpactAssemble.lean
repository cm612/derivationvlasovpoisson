module
public import RepulsiveChaos.Fast.Impact.ImpactScalars
public import RepulsiveChaos.Stress.Pressure

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- P6.12 as an independent proof from the previously declared pressure
and physical-budget inputs, with common P3 geometry and finite stress. -/
theorem fast_impact_budget_of_inputs (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta)
    (hσ : 0 < sigma) (hσ' : sigma ≤ 1/2) (hB : 0 ≤ B)
    (c K : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hK : 1 ≤ K) (hgeom : FastGeometryAt c K)
    (hCube : ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → ∀ (P : CoordinateProj d) H s R offset, (d=1 ∨ d=2) →
      speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
      (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
        ENNReal.ofReal ((cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))) ≤
        ENNReal.ofReal (C*R*(stressJReal p a s)^(1+1/(d:ℝ))))
    (hBudget : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      ∀ s ∈ Icc 0 p.T, budgetW p a s ≤ C*logScale p.N*p.lam*(stressJReal p a s)^2 ∧
        budgetT p a s ≤ C*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      p.T ≤ (p.N:ℝ)^(1/2:ℝ) → ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T →
      rho ∈ Icc (1/2:ℝ) 1 → stressJ p a s < ⊤ →
      ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e then
          ENNReal.ofReal (impactParameter a H i j e + excursionDirection a H i j e) else 0) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+
        p.lam*(stressJReal p a s)^2)) := by
  obtain ⟨Cnear,hCnear,Nnear,hnear⟩ := omega_near_budget_half D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Cfast,hCfast,hfast⟩ := omega_fastsource_budget
  obtain ⟨Cshell,hCshell,hshell⟩ := shell_triple_budget_of_input D hD c K hc hc1 hK hgeom hCube
  obtain ⟨Cext,hCext,hext⟩ := active_exterior_pair_integral_bound
  obtain ⟨Crot,hCrot,hrot⟩ := omega_rotation_charge
  obtain ⟨Cb,hCb,Nb,hb⟩ := hBudget
  have hCgp : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  let C := 12*K*(2*ProfileFamily.Cg*Cb+Crot*K*(Cnear+Cfast*Cb+Cshell+Cext*B))
  refine ⟨C,1,by dsimp [C]; positivity,by norm_num,max Nnear Nb,?_⟩
  intro n p a hp hN ha hT H s rho hH hs hrho hJ
  have hH1 := hH.choose_spec.2.1
  have hsig : p.sigma ≤ 1/2 := hp.2.2.1 ▸ hσ'
  have hL := pressure_logScale_one_le p ha.valid
  have hLn : 0 ≤ logScale p.N := by linarith
  have hlam := ha.valid.2.2.2.2.2.2.2.1.le
  have hNp : (1:ℝ) ≤ p.N := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) ha.valid.1)
  have hNpow : 1 ≤ (p.N:ℝ)^(p.sigma/2) := Real.one_le_rpow hNp (by have hh := ha.valid.2.2.2.2.2.1; positivity)
  have hj : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  have hk := stressJReal_ge_k p a s hJ
  have hWn := ((StressRest.budgets_continuous_nonneg p a ha).2.2.2.1 s hs).1
  have hTn := ((StressRest.budgets_continuous_nonneg p a ha).2.2.2.1 s hs).2.1
  have hEn := ((StressRest.budgets_continuous_nonneg p a ha).2.2.2.1 s hs).2.2.2
  have ⟨hW,hTb⟩ := hb p a hp ((le_max_right _ _).trans hN) ha s hs
  let U := Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)
  let V := p.lam*(stressJReal p a s)^2
  let Z := logScale p.N*((p.N:ℝ)^(p.sigma/2)*U+V)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hUV : U ≤ Z := by
    calc
      _ ≤ (p.N:ℝ)^(p.sigma/2)*U := le_mul_of_one_le_left hU hNpow
      _ ≤ (p.N:ℝ)^(p.sigma/2)*U+V := le_add_of_nonneg_right hV
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hL
  have hVZ : logScale p.N*V ≤ Z := by
    dsimp [Z]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hLn
  have hVZ' : V ≤ Z := (le_mul_of_one_le_left hV hL).trans hVZ
  have hKZ : logScale p.N*((p.N:ℝ)^(p.sigma/2)*U) ≤ Z := by
    dsimp [Z]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hV) hLn
  have hWB : budgetW p a s ≤ Cb*Z := by
    calc
      _ ≤ Cb*(logScale p.N*V) := by dsimp [V]; convert hW using 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hVZ hCb.le
  have hTB : budgetT p a s ≤ Cb*Z := hTb.trans (by dsimp [U] at hUV; nlinarith [mul_le_mul_of_nonneg_left hUV hCb.le])
  have hCg0 : (0:ℝ) ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
  have hCross : ENNReal.ofReal (ProfileFamily.Cg*(budgetT p a s+budgetW p a s)/H^2) ≤ ENNReal.ofReal (2*ProfileFamily.Cg*Cb*Z) := by
    apply ENNReal.ofReal_le_ofReal
    refine (div_le_self (mul_nonneg hCg0 (add_nonneg hTn hWn)) (by nlinarith)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hTB hWB) hCg0]
  have hNear : ell p H*(p.k:ℝ)^2 ≤ Z := by
    calc
      _ ≤ p.lam*(stressJReal p a s)^2 := mul_le_mul (ell_le_lam p ha.valid H hH1)
        (pow_le_pow_left₀ (by positivity) hk _) (sq_nonneg _) hlam
      _ ≤ _ := hVZ'
  have hFast : Real.sqrt (ell p H*p.k)*budgetW p a s/H^2 ≤ Cb*Z := by
    refine (div_le_self (by positivity) (by nlinarith)).trans ?_
    exact (mul_le_of_le_one_left hWn (sqrt_ell_k_le_one p ha.valid H hH1)).trans hWB
  have hExt : Real.sqrt (ell p H*p.k)*budgetE a s/H ≤ B*Z := by
    refine (impact_exterior_scalar p a ha H s hH1 hs hJ).trans ?_
    rw [hp.2.2.2]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hUV hB
  let X := ∫⁻ τ in Icc 0 (H*s),forceDirPart p a H s rho c (fun _ _ _ => True) τ
  let Y := ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∫⁻ τ in Icc 0 (H*s),
    activeFastDurationENN p a H s rho c τ i j*ENNReal.ofReal ((‖a.f (τ/H) i‖+‖a.f (τ/H) j‖)/H^2))
  have hx : X ≤ ENNReal.ofReal ((Cnear+Cfast*Cb+Cshell)*Z) := by
    refine (forceDirPart_integral_cover p a ha H s rho c hH hs).trans ?_
    refine (add_le_add (add_le_add (hnear p a hp ((le_max_left _ _).trans hN) ha hT H s rho c hH hs hrho hc hc1)
      (hfast p a ha H s rho c hH hs hrho hc hc1)) (hshell p a hp.1 ha hsig H s rho hH hs hrho hJ)).trans ?_
    have hn : Cnear*ell p H*(p.k:ℝ)^2 ≤ Cnear*Z := by linarith [mul_le_mul_of_nonneg_left hNear hCnear.le]
    have hf : Cfast*Real.sqrt (ell p H*p.k)*budgetW p a s/H^2 ≤ Cfast*Cb*Z := by
      convert mul_le_mul_of_nonneg_left hFast hCfast.le using 1 <;> ring
    have hsh : Cshell*logScale p.N*((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)) ≤ Cshell*Z := by
      convert mul_le_mul_of_nonneg_left hKZ hCshell.le using 1 <;> dsimp [U] <;> ring
    refine (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hn) (ENNReal.ofReal_le_ofReal hf)) (ENNReal.ofReal_le_ofReal hsh)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hy : Y ≤ ENNReal.ofReal (Cext*B*Z) := by
    refine (hext p a ha H s rho c hH hs hrho hc hc1).trans ?_
    apply ENNReal.ofReal_le_ofReal
    convert mul_le_mul_of_nonneg_left hExt hCext.le using 1 <;> ring
  refine (impact_charge_split p a ha hsig H s rho c K hK hgeom hH hs hrho).trans ?_
  refine (mul_le_mul_right (add_le_add hCross (hrot p a ha hsig H s rho c K hH hs hrho hK hgeom)) _).trans ?_
  refine (mul_le_mul_right (add_le_add_right (mul_le_mul_right (add_le_add hx hy) _) _) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity : 0 ≤ Crot*K),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity : 0 ≤ 12*K),Real.rpow_one]
  apply ENNReal.ofReal_le_ofReal
  dsimp [C,Z,U,V]
  ring_nf; exact le_rfl

end RepulsiveChaos
