module
public import RepulsiveChaos.Fast.Impact.ShellBudget

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- Common P3 choice of excursion constants, expressed as a reusable predicate. -/
def FastGeometryAt (c K : ℝ) : Prop :=
  ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → p.sigma ≤ 1/2 → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → ∀ (i j : Fin n) (e : ℝ × ℝ),
      i ≠ j → retainedExcursion a H s rho i j e → fastPassage p a H c i j e →
      fastExteriorGood a H c i j e →
      ∀ τ ∈ Icc e.1 e.2, 1/(K*(e.2-e.1)) ≤ ‖scaledW a H τ i j‖ ∧ ‖scaledW a H τ i j‖ ≤ 2

theorem fast_geometryAt_exists : ∃ c K : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ K ∧ FastGeometryAt c K := by
  obtain ⟨c,K,hc,hc1,hK,h⟩ := fast_speed_geometry_checked
  refine ⟨c,K,hc,hc1,hK,?_⟩
  intro n p a ha hσ H s rho hH hs hrho i j e hij he hf hg τ ht
  have hh := (h p a ha hσ H s rho hH hs hrho i j e hij he hf hg).1 τ ht
  exact ⟨hh.1,hh.2.2⟩

theorem goodGeometryAt {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho c K : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (hσ : p.sigma ≤ 1/2) (hgeom : FastGeometryAt c K)
    (τ : ℝ) (i j : Fin n) (hd : 0 < goodDuration p a H s rho c τ i j) :
    1/(K*goodDuration p a H s rho c τ i j) ≤ ‖scaledW a H τ i j‖ ∧ ‖scaledW a H τ i j‖ ≤ 2 := by
  obtain ⟨e,he,hgood,hval⟩ := goodDuration_active p a H s rho c τ i j hd
  rw [hval]
  exact hgeom p a ha hσ H s rho hH hs hrho i j e he.1 he.2.1 he.2.2.1 hgood τ (Ioo_subset_Icc_self he.2.2.2)

/-- P6.10, relative to the already-declared cube pressure estimate
and the common small-c P3 geometry (both are theorem inputs, not new axioms). -/
theorem shell_triple_budget_of_input (D : ℝ) (hD : 0 < D)
    (c K : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hK : 1 ≤ K) (hgeom : FastGeometryAt c K)
    (hCube : ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → ∀ (P : CoordinateProj d) H s R offset, (d=1 ∨ d=2) →
      speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
      (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
        ENNReal.ofReal ((cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))) ≤
        ENNReal.ofReal (C*R*(stressJReal p a s)^(1+1/(d:ℝ)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      p.D = D → StressData p a → p.sigma ≤ 1/2 →
      ∀ (H s rho : ℝ), speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      stressJ p a s < ⊤ →
      (∫⁻ τ in Icc 0 (H*s), forceDirPart p a H s rho c
        (fun τ i l => (1/(p.N:ℝ) ≤ scaledR a H τ i l ∧ scaledR a H τ i l < 1 ∨
          1 ≤ scaledR a H τ i l) ∧ ‖scaledW a H τ i l‖ ≤ 1) τ) ≤
        ENNReal.ofReal (C*logScale p.N*((p.N:ℝ)^(p.sigma/2)*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ))) := by
  obtain ⟨C₁,hC₁,hrow⟩ := good_duration_squared_bound D hD
  obtain ⟨C₂,hC₂,hcube⟩ := hCube
  have hCg0 : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  refine ⟨20736*ProfileFamily.Cg*C₁*C₂*K,by positivity,?_⟩
  intro n p a hp ha hσ H s rho hH hs hrho hJ
  have hlog : 0 ≤ logScale p.N := by
    have hn : (1:ℝ) ≤ p.N := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) ha.valid.1)
    unfold logScale
    exact Real.log_nonneg (by linarith)
  have hr : ∀ τ ∈ Icc 0 (H*s), ∀ i : Fin n, (∑ j,shellQ p a H s rho c τ i j) ≤ C₁*logScale p.N := by
    intro τ ht i
    unfold shellQ
    rw [← Finset.mul_sum]
    exact hrow p a hp ha H s rho c hH hs hrho hc hc1 τ ht i
  have hcp : ∀ R > 0, ∀ k : Fin 3, ∀ offset : Pos, (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a (pressurePlane k) H τ b (cubeLabels a H τ R offset b Q)).det^(1/2:ℝ))) ≤
      ENNReal.ofReal (C₂*R*(stressJReal p a s)^(3/2:ℝ)) := by
    intro R hR k offset
    have hh := hcube p a ha (pressurePlane k) H s R offset (Or.inr rfl) hH hs hR hJ
    convert hh using 2 <;> norm_num
  refine (shell_budget_of_geometry p a ha H s rho c (C₁*logScale p.N) C₂ K (by positivity) hC₂.le hK hH hs hrho hσ hr
    (fun τ _ i j hd => goodGeometryAt p a ha H s rho c K hH hs hrho hσ hgeom τ i j hd) hcp).trans_eq ?_
  congr 1
  ring

end RepulsiveChaos
