module
public import RepulsiveChaos.Stress.BudgetFacts
public import RepulsiveChaos.Stress.Pressure.Action
public import RepulsiveChaos.Stress.Pressure.Kernel
public import RepulsiveChaos.Stress.Pressure.Cube
public import RepulsiveChaos.Stress.Pressure.Determinant
public import RepulsiveChaos.Stress.Pressure.Meas
public import RepulsiveChaos.Stress.Pressure.Translate
public import RepulsiveChaos.Stress.Pressure.Assemble
public import RepulsiveChaos.Stress.Pressure.CubeBound
public import RepulsiveChaos.Stress.Pressure.Plane
public import RepulsiveChaos.Stress.Pressure.Line
public import RepulsiveChaos.Stress.Pressure.PhysicalLine
public import RepulsiveChaos.Stress.Pressure.FastCount
public import RepulsiveChaos.Stress.Pressure.MixActual
public import RepulsiveChaos.Stress.Pressure.BudgetB
public import RepulsiveChaos.Stress.Pressure.BudgetW
public import RepulsiveChaos.Stress.Pressure.Continuation

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- D8: convolution gives PSD integrable entries and action bound under arbitrary
admissible translated tests (X4 determinant_integrability then applies). -/
theorem projected_stress_facts {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (hd : d=1 ∨ d=2)
    (H s R : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hR : 0 < R)
    (b : Frame) :
    (∀ z, PSD (projectedStress p a P H s R b z)) ∧
    (∀ i j, Measurable (fun z => projectedStress p a P H s R b z i j) ∧
      Integrable (fun z => projectedStress p a P H s R b z i j)) ∧
    ∀ φ : Space (d+1) → ℝ, AdmissibleTest φ →
      ENNReal.ofReal (∫ z, pairTrace (projectedStress p a P H s R b z) (hessianMatrix φ z)) ≤
        frameActionSup p a P H s b := by
  exact ⟨pressure_projectedStress_PSD p a ha.valid P H s R b,
    fun i j => ⟨pressure_entry_measurable p a ha P H s R hH hs hR b i j,
      pressure_entry_integrable p a ha P H s R hH hs hR b i j⟩,
    projected_stress_action_proof p a ha P H s R hH hs hR b⟩

/-- D8: determinant pressure using the already specified X1–X4 theorem.
D3a supplies J finite. -/
theorem projected_determinant_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ (P : CoordinateProj d) H s R, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
    ∀ b : Frame,
      (∫⁻ z, ENNReal.ofReal ((projectedStress p a P H s R b z).det^(1/(d:ℝ)))) ≤
        ENNReal.ofReal (C*((frameActionSup p a P H s b).toReal)^(1+1/(d:ℝ))) := by
  exact pressure_determinant_of_inputs determinant_integrability
    (fun p a ha P hd H s R hH hs hR b => projected_stress_facts p a ha P hd H s R hH hs hR b)

/-- D9: determinant identity for nonempty cubes, pressure is zero for empty cubes.
Cube translation and physical bin membership are actual filtered finite sets. -/
theorem cube_matrix_identity {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (m : Finset (Fin n)) :
    (m.Nonempty → (cubeMatrix p a P H τ b m).det =
      (m.card:ℝ)*(projectMatrix P ((m.card:ℝ)⁻¹ • cubeVel a H τ m +
        cubeForce p a H τ m)).det) ∧
    (m=∅ → cubeMatrix p a P H τ b m=0) := by
  exact pressure_cube_det_of_input (@cube_det_identity) p a P H τ b m

/-- D9 (III:eq:cube): all bins/cubes, no omitted unbounded sum.
D8 supplies determinant-integrable convolution. -/
theorem cube_pressure_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ (P : CoordinateProj d) H s R offset, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
    (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^(1+1/(d:ℝ))) := by
  exact pressure_cube_bound_of_input projected_determinant_bound

/-- D12 (III:eq:plane): sum of three plane pressures controls mixed trace. -/
theorem cube_plane_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ H s R offset, speedScale p H → s ∈ Icc 0 p.T →
    0 < R → stressJ p a s < ⊤ →
    (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal (Real.sqrt (mixedTrace
        (cubeVel a H τ (cubeLabels a H τ R offset b Q))
        (cubeForce p a H τ (cubeLabels a H τ R offset b Q))))) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^(3/2:ℝ)) := by
  exact pressure_plane_bound_of_input cube_pressure_bound

/-- D10 (III:eq:fast): line determinant and averaging translated grids. -/
theorem stress_line_fast :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ s, s ∈ Icc 0 p.T → stressJ p a s < ⊤ →
    (∀ u > 0,
      (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
        if relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1 then ‖relV a t i j‖^2 else 0) ≤
        C*u*(stressJReal p a s)^2) ∧
    (∀ H, speedScale p H → ∀ u > 0,
      (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
        if relR a t i j ≤ u ∧ H/2 < ‖relV a t i j‖ ∧ ‖relV a t i j‖ ≤ H then
          ‖relV a t i j‖ else 0) ≤ C*u*(stressJReal p a s)^2) ∧
    (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
      if 1 < ‖relV a t i j‖ then stressMu (relR a t i j)^2 else 0) ≤ C*(stressJReal p a s)^2 := by
  obtain ⟨C,hC,hcube⟩ := cube_pressure_bound
  refine ⟨768*C,by positivity,?_⟩
  intro n p a ha s hs hJ
  have hc (H u : ℝ) (hH : speedScale p H) (hu : 0 < u) :
      ∀ k : Fin 3, ∀ offset : Pos,
        (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
        ENNReal.ofReal ((cubeMatrix p a (pressureAxis k) H τ b
          (cubeLabels a H τ (4*u) offset b Q)).det)) ≤
        ENNReal.ofReal (C*(4*u)*(stressJReal p a s)^2) := by
    intro k offset
    have hh := hcube p a ha (pressureAxis k) H s (4*u) offset (Or.inl rfl)
      hH hs (by positivity) hJ
    norm_num at hh
    exact hh
  have hfast (H : ℝ) (hH : speedScale p H) (u : ℝ) (hu : 0 < u) :
      (∫ t in Icc 0 s, pressurePairSum a (pressureFastShell H u) t) ≤
        96*C*u*(stressJReal p a s)^2 :=
    pressure_line_fast_shell p a ha H s u hu hH hs C hC.le (hc H u hH hu)
  refine ⟨?_,?_,?_⟩
  · intro u hu
    have hh := pressure_line_physical_close p a ha 1 s u hu
      (pressure_speed_one p ha.valid) hs C hC.le (hc 1 u (pressure_speed_one p ha.valid) hu)
    simp [pressurePhysicalDensity] at hh
    refine hh.trans ?_
    nlinarith [mul_nonneg (mul_nonneg hC.le hu.le) (sq_nonneg (stressJReal p a s))]
  · intro H hH u hu
    have hh := hfast H hH u hu
    unfold pressurePairSum pressureFastShell at hh
    refine hh.trans ?_
    nlinarith [mul_nonneg (mul_nonneg hC.le hu.le) (sq_nonneg (stressJReal p a s))]
  · have hcount (u : ℝ) (hu : 0 < u) :
      (∫ t in Icc 0 s, pressurePairSum a (pressureFastCount u) t) ≤
        (192*C*(stressJReal p a s)^2)*u := by
      have hh := pressure_fastCount_bound p a ha s hs u hu
        (96*C*(stressJReal p a s)^2) (by positivity) (fun H hH => by
          convert hfast H hH u hu using 1 <;> ring)
      convert hh using 1 <;> ring
    have hh := pressure_fastMu_bound p a ha s hs
      (192*C*(stressJReal p a s)^2) (by positivity) hcount
    unfold pressurePairSum pressureFastMu at hh
    convert hh using 1 <;> ring


/-- D11 (III:eq:mix): count triples allowing repetition of the two neighbors. -/
theorem stress_line_mix (sigma : ℝ) (hσ : 0 < sigma) (hσ' : sigma < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    p.sigma=sigma → StressData p a → ∀ s, s ∈ Icc 0 p.T → stressJ p a s < ⊤ →
    ∀ u > 0, dimForce p u*(∫ t in Icc 0 s, ∑ i,
      (slowShellCount a t u i:ℝ)*(slowCount a t u i:ℝ)) ≤ C*(stressJReal p a s)^2 := by
  obtain ⟨C,hC,hcube⟩ := cube_pressure_bound
  have hCg : (0:ℝ) < ProfileFamily.Cg := by linarith [ProfileFamily.one_le]
  refine ⟨ProfileFamily.Cg^2*(768*C),by positivity,?_⟩
  intro n p a hp ha s hs hJ u hu
  refine le_trans ?_ (le_of_eq (by ring : ProfileFamily.Cg^2*(768*C*(stressJReal p a s)^2) = ProfileFamily.Cg^2*(768*C)*(stressJReal p a s)^2))
  apply pressure_mix_actual p a ha s hs u hu C hC.le
  intro k offset
  have hh := hcube p a ha (pressureAxis k) 1 s (8*u) offset (Or.inl rfl)
    (pressure_speed_one p ha.valid) hs (by positivity) hJ
  norm_num at hh
  exact hh


/-- D10–D12: all three unconditional pressure bounds, after D3a finiteness. -/
theorem stress_three_budgets (D Delta sigma B : ℝ) (hDelta : 0 < Delta)
    (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      ∀ s ∈ Icc 0 p.T,
      budgetB p a s ≤ C*logScale p.N*(stressJReal p a s)^2 ∧
      budgetW p a s ≤ C*logScale p.N*p.lam*(stressJReal p a s)^2 ∧
      budgetT p a s ≤ C*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ) := by
  obtain ⟨Cline,hCline,hline⟩ := stress_line_fast
  obtain ⟨Cmix,hCmix,hmix⟩ := stress_line_mix sigma hsigma hsigma'
  obtain ⟨Ccube,hCcube,hcube⟩ := cube_pressure_bound
  obtain ⟨Ca,hCa,N₀,haction⟩ := stress_action_bound D Delta sigma B hDelta hD hsigma hsigma' hB
  let K₀ := 1+Cline+Cmix
  let CB := pressureBConstant D sigma*K₀
  let CW := ProfileFamily.Cg*(4*(4+2*D)*K₀)
  let CT := 3456*Ccube*ProfileFamily.Cg*Real.sqrt ProfileFamily.Cg
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  have hK₀ : 0 < K₀ := by unfold K₀; positivity
  have hCB : 0 < CB := mul_pos (pressure_BConstant_pos D sigma hD hsigma') hK₀
  have hCW : 0 < CW := by unfold CW; positivity
  have hCT : 0 < CT := by unfold CT; positivity
  refine ⟨CB+CW+CT,by positivity,N₀,?_⟩
  intro n p a hp hN ha s hs
  obtain ⟨_,hJ,hkJ⟩ := haction p a hp hN ha s hs
  have hJ0 : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  have hk1 : (1:ℝ) ≤ p.k := by exact_mod_cast ha.valid.2.1
  have hJ1 := hk1.trans hkJ
  let K := K₀*(stressJReal p a s)^2
  have hK : 1 ≤ K := by
    unfold K K₀
    nlinarith [mul_nonneg (add_nonneg hCline.le hCmix.le) (sq_nonneg (stressJReal p a s))]
  have hlK : Cline*(stressJReal p a s)^2 ≤ K := by
    unfold K K₀
    nlinarith [mul_nonneg (add_nonneg zero_le_one hCmix.le) (sq_nonneg (stressJReal p a s))]
  have hmK : Cmix*(stressJReal p a s)^2 ≤ K := by
    unfold K K₀
    nlinarith [mul_nonneg (add_nonneg zero_le_one hCline.le) (sq_nonneg (stressJReal p a s))]
  obtain ⟨hslow,hfast,hmu⟩ := hline p a ha s hs hJ
  have hbb := pressure_budgetB_of_inputs p a ha s hs K hK (hmu.trans hlK) (fun u hu =>
    (hmix p a hp.2.2.1 ha s hs hJ u hu).trans hmK)
  have hww := pressure_budgetW_of_line p a ha s hs K (by linarith) (fun u hu => by
      refine (hslow u hu).trans ?_
      calc
        _ = (Cline*(stressJReal p a s)^2)*u := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hlK hu.le)
    (fun H hH u hu => by
      refine (hfast H hH u hu).trans ?_
      calc
        _ = (Cline*(stressJReal p a s)^2)*u := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hlK hu.le)
  have htt := pressure_budgetT_of_cube p a ha s hs Ccube hCcube.le (fun u hu k offset => by
    have h := hcube p a ha (pressurePlane k) 1 s (4*u) offset (Or.inr rfl)
      (pressure_speed_one p ha.valid) hs (by positivity) hJ
    rw [one_mul] at h
    convert h using 2 <;> norm_num)
  have hlog : 0 ≤ logScale p.N := zero_le_one.trans (pressure_logScale_one_le p ha.valid)
  have hL := ha.valid.2.2.2.2.2.2.2.1
  rw [hp.1,hp.2.2.1] at hbb
  rw [hp.1] at hww
  refine ⟨hbb.trans ?_,hww.trans ?_,htt.trans ?_⟩
  · change pressureBConstant D sigma*logScale p.N*(K₀*(stressJReal p a s)^2) ≤ _
    calc
      _ = CB*(logScale p.N*(stressJReal p a s)^2) := by unfold CB; ring
      _ ≤ (CB+CW+CT)*(logScale p.N*(stressJReal p a s)^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · change 4*(4+2*D)*logScale p.N*(ProfileFamily.Cg*p.lam)*(K₀*(stressJReal p a s)^2) ≤ _
    calc
      _ = CW*(logScale p.N*p.lam*(stressJReal p a s)^2) := by unfold CW; ring
      _ ≤ (CB+CW+CT)*(logScale p.N*p.lam*(stressJReal p a s)^2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · change 3456*Ccube*ProfileFamily.Cg*Real.sqrt (ProfileFamily.Cg*p.lam)*(stressJReal p a s)^(3/2:ℝ) ≤ _
    rw [Real.sqrt_mul hCg.le]
    calc
      _ = CT*(Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)) := by ring
      _ ≤ (CB+CW+CT)*(Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring


/-- D3b/D13: first contact, after D3a and D10–D12; prefix input is proved
in G13 for the actual full repulsive dynamics. -/
theorem stress_continuation (D Delta sigma B delta' Cinput : ℝ) (hDelta : 0 < Delta)
    (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B)
    (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2) (hC : 0 < Cinput) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput →
      ∀ s ∈ Icc 0 p.T, budgetZ p a s < 2*p.k ∧ stressJReal p a s ≤ 2*C₀*p.k := by
  obtain ⟨Ca,hCa,Na,haction⟩ := stress_action_bound D Delta sigma B hDelta hD hsigma hsigma' hB
  obtain ⟨Cb,hCb,Nb,hbudgets⟩ := stress_three_budgets D Delta sigma B hDelta hD hsigma hsigma' hB
  let R := max 1 Ca
  have hR : 1 ≤ R := le_max_left _ _
  have hCaR : Ca ≤ R := le_max_right _ _
  obtain ⟨Ns,hsmall⟩ := pressure_contact_smallness Delta delta' R Cb Cinput hDelta hd''
  obtain ⟨_,_,hExc⟩ := excursion_budget_facts
  refine ⟨R,by linarith,max Na (max Nb Ns),?_⟩
  intro n p a hp hN ha hprefix
  have hNa : Na ≤ p.N := (le_max_left _ _).trans hN
  have hNb : Nb ≤ p.N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNs : Ns ≤ p.N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hk : 0 < (p.k:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ha.valid.2.1)
  obtain ⟨_,_,_,hcont,hzero⟩ := hExc p a ha
  have hJ (s : ℝ) (hs : s ∈ Icc 0 p.T) : stressJReal p a s ≤ Ca*budgetZ p a s := by
    obtain ⟨hJZ,hJfin,hkJ⟩ := haction p a hp hNa ha s hs
    exact pressure_action_real_le p a s Ca ha.valid hCa hJfin hkJ hJZ
  have hno : ∀ s ∈ Icc 0 p.T, budgetZ p a s < 2*(p.k:ℝ) :=
    pressure_no_contact p.T p.k ha.valid.2.2.1 hk (budgetZ p a) hcont hzero (by
      intro t ht hcontact
      have hJt := hJ t ht
      rw [hcontact] at hJt
      have hJt' : stressJReal p a t ≤ 2*R*(p.k:ℝ) := hJt.trans (by
        nlinarith [mul_le_mul_of_nonneg_right hCaR hk.le])
      have hh := pressure_contact_excluded p a ha.valid t R Cb Cinput delta' hR hCb.le hC.le hJt'
        (hbudgets p a hp hNb ha t ht) (hprefix t ht hcontact.le) (by
          rw [hp.2.1]
          exact hsmall p.N hNs)
      linarith)
  intro s hs
  refine ⟨hno s hs,(hJ s hs).trans ?_⟩
  calc
    _ ≤ Ca*(2*(p.k:ℝ)) := mul_le_mul_of_nonneg_left (hno s hs).le hCa.le
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hCaR hk.le]


end RepulsiveChaos
