module
public import RepulsiveChaos.Fast.Passage.GoodBudget
public import RepulsiveChaos.Fast.Impact.ImpactHalf

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- P7.11 independent of the still-open D3a action input. Common c is
explicit, and the time horizon is N^(1/2). -/
theorem fast_passage_budget_of_impact (D Delta sigma B : ℝ) (hD : 0 < D) (hDelta : 0 < Delta)
    (hσ : 0 < sigma) (hσ' : sigma ≤ 1/2) (hB : 0 ≤ B)
    (c K : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hK : 1 ≤ K) (hgeom : FastGeometryAt c K)
    (hImpact : ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      p.T ≤ (p.N:ℝ)^(1/2:ℝ) → ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T →
      rho ∈ Icc (1/2:ℝ) 1 → stressJ p a s < ⊤ →
      ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e then
          ENNReal.ofReal (impactParameter a H i j e+excursionDirection a H i j e) else 0) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+
        p.lam*(stressJReal p a s)^2))) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      p.T ≤ (p.N:ℝ)^(1/2:ℝ) → ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) →
      speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → stressJ p a s < ⊤ →
      ∀ tests : FrameTests d, tests.Valid →
      levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+
        p.lam*(stressJReal p a s)^2)) := by
  obtain ⟨Ci,Ai,hCi,hAi,Ni,hi⟩ := hImpact
  obtain ⟨Ca,hCa,Na,haff⟩ := affine_excursion_le_at D hD K hK
  obtain ⟨Ck,Ak,hCk,hAk,Nk,hkin⟩ := affine_kinetic_budget D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Ct,hCt,Nt,htrim⟩ := trim_frame_budget_select D hD
  obtain ⟨Ce,hCe,hext⟩ := fast_exterior_discard_checked c hc hc1
  let C := Ce*B+Ct+(Ca+1)*(Ci+4+Ck)
  let A := Ai+Ak
  refine ⟨C,A,by dsimp [C]; positivity,by dsimp [A]; positivity,max Ni (max Na (max Nk Nt)),?_⟩
  intro n d p a hp hN ha hT P H s rho hd hH hs hrho hJ tests ht
  have hNi : Ni ≤ p.N := (le_max_left _ _).trans hN
  have hNa : Na ≤ p.N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNk : Nk ≤ p.N := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hNt : Nt ≤ p.N := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hsig : p.sigma ≤ 1/2 := hp.2.2.1 ▸ hσ'
  let tests' := trimFrames p tests
  have ht' : tests'.Valid := fun b hb => ht b (Finset.mem_filter.mp hb).1
  have htrim' : ∀ b ∈ tests'.frames,‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) := fun b hb => (Finset.mem_filter.mp hb).2
  let good (i j : Fin n) (e : ℝ × ℝ) := fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e
  let bad (i j : Fin n) (e : ℝ × ℝ) := fastPassage p a H c i j e ∧ ¬fastExteriorGood a H c i j e
  let U := Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)
  let V := p.lam*(stressJReal p a s)^2
  let Base := (p.N:ℝ)^(p.sigma/2)*U+V
  let Z := (logScale p.N)^A*Base
  have hJ' : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  have hlam := ha.valid.2.2.2.2.2.2.2.1.le
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hBase : 0 ≤ Base := by dsimp [Base]; positivity
  have hlog := pressure_logScale_one_le p ha.valid
  have hlogn : 0 ≤ logScale p.N := by linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hN1 : (1:ℝ) ≤ p.N := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) ha.valid.1)
  have hpow : 1 ≤ (p.N:ℝ)^(p.sigma/2) := Real.one_le_rpow hN1 (by have hh := ha.valid.2.2.2.2.2.1; positivity)
  have hUB : U ≤ (p.N:ℝ)^(p.sigma/2)*U := le_mul_of_one_le_left hU hpow
  have hUV : U+V ≤ Base := add_le_add_left hUB _
  have hBZ : Base ≤ Z := le_mul_of_one_le_left hBase (Real.one_le_rpow hlog hA)
  have hUZ : U ≤ Z := (le_add_of_nonneg_right hV).trans (hUV.trans hBZ)
  have hVZ : V ≤ Z := (le_add_of_nonneg_left (by positivity : 0 ≤ (p.N:ℝ)^(p.sigma/2)*U)).trans hBZ
  have hsmall : ell p H*(p.k:ℝ)^2 ≤ V := by
    unfold V
    exact mul_le_mul (ell_le_lam p ha.valid H hH.choose_spec.2.1)
      (pow_le_pow_left₀ (by positivity) (stressJReal_ge_k p a s hJ) _) (sq_nonneg _) hlam
  have hBad : levelBudget p a P H s rho tests bad ≤ ENNReal.ofReal (Ce*B*Z) := by
    refine (hext p a ha P H s rho hH hs hrho tests ht).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hh := impact_exterior_scalar p a ha H s hH.choose_spec.2.1 hs hJ
    rw [hp.2.2.2,mul_assoc] at hh
    calc
      _ = Ce*(Real.sqrt (ell p H*p.k)*budgetE a s/H) := by ring
      _ ≤ Ce*(B*U) := mul_le_mul_of_nonneg_left hh hCe.le
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUZ hB) hCe.le
  have hTrim : levelBudget p a P H s rho tests good ≤ levelBudget p a P H s rho tests' good+ENNReal.ofReal (Ct*Z) := by
    refine (htrim p a hp.1 hNt ha P H s rho hH hs hrho tests ht good).trans ?_
    apply add_le_add_right
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsmall.trans hVZ) hCt.le
  have hImpactZ := hi p a hp hNi ha hT H s rho hH hs hrho hJ
  rw [mul_assoc ((p.N:ℝ)^(p.sigma/2)) (Real.sqrt p.lam) ((stressJReal p a s)^(3/2:ℝ))] at hImpactZ
  have hImpactZ' : ENNReal.ofReal (Ci*(logScale p.N)^Ai*Base) ≤ ENNReal.ofReal (Ci*Z) := by
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hlog (show Ai ≤ A by dsimp [A]; linarith)) hBase) hCi.le
  have hKinetic := hkin p a hp hNk ha P H s rho c hd hH hs hrho hc hc1 hJ tests' (fun b hb => (ht' b hb).1) htrim'
  have hKineticZ : ENNReal.ofReal (Ck*(logScale p.N)^Ak*(U+V)) ≤ ENNReal.ofReal (Ck*Z) := by
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hlog (show Ak ≤ A by dsimp [A]; linarith)) hUV (add_nonneg hU hV) (by positivity)
    · exact hCk.le
  have hKinetic' : ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e then
          ENNReal.ofReal ((e.2-e.1)*(∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests' i+kineticRow p a P H τ tests' j)) else 0) ≤ ENNReal.ofReal (Ck*Z) := by
    have he (τ : ℝ) (i j : Fin n) : (∑ b ∈ tests'.frames,
      (frameChi a H τ b i*metricKinetic p a P H τ b (tests'.test b) i+
      frameChi a H τ b j*metricKinetic p a P H τ b (tests'.test b) j)) =
      kineticRow p a P H τ tests' i+kineticRow p a P H τ tests' j := by unfold kineticRow; rw [Finset.sum_add_distrib]
    simp_rw [he] at hKinetic
    exact hKinetic.trans hKineticZ
  have hGood : levelBudget p a P H s rho tests' good ≤ ENNReal.ofReal ((Ca+1)*(Ci+4+Ck)*Z) := by
    refine (good_levelBudget_of_affine p a ha hsig P H s rho c K Ca hK hCa hgeom hH hs hrho tests' ht'
      (haff p a hp.1 hNa ha hsig P H s rho c hd hH hs hrho hc hc1 hgeom tests' ht' htrim')).trans ?_
    have hSmallENN : ENNReal.ofReal (4*ell p H*(p.k:ℝ)^2) ≤ ENNReal.ofReal (4*Z) := by
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_left (hsmall.trans hVZ) (by norm_num : (0:ℝ)≤4)
      linarith
    refine (mul_le_mul_right (add_le_add (add_le_add (hImpactZ.trans hImpactZ') hSmallENN) hKinetic') _).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf
    exact le_rfl
  refine (levelBudget_split p a P H s rho c tests).trans ?_
  refine (add_le_add hBad (hTrim.trans (add_le_add_left hGood _))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [C,Z,Base,U,V]
  ring_nf
  exact le_rfl

end RepulsiveChaos
