module

public import RieszChaos.ProofsB.S10.Counterexample.CornerDilation

/-!
# A translated-Gaussian defect at unit time offset

A global smooth translated-Gaussian characteristic flow has a nonzero
small-offset time-translation defect.  Riesz--Vlasov dilation moves that
defect to offset one.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal Real BigOperators ContDiff

namespace RieszChaos

open RieszChaos.I1 RieszChaos.ProofsB RieszChaos.ProofsB.S10 S5Counterexample

/-! ## A global smooth characteristic flow for the translated Gaussian -/

theorem exists_gaussFlow_global (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) (c : Pos) :
    ∃ Φ : ℝ → ℝ → Phase → Phase,
      IsVlasovCharacteristicFamily α 1 (gaussFlowDensity c) Φ ∧
      CoulombCutoff.IsTimeDepFlow
        (fun t z => vlasovField α (gaussFlowDensity c) t z) Φ ∧
      (∀ r s t : ℝ, ∀ x : Phase, Φ r t x = Φ r s (Φ s t x)) ∧
      (∀ σ : ℝ, ContDiff ℝ 1 (fun p : ℝ × Phase => Φ p.1 σ p.2)) ∧
      (∀ σ : ℝ, ContDiff ℝ 1 (fun p : ℝ × Phase => Φ σ p.1 p.2)) := by
  let G : ℝ → Pos → Pos := gaussFieldTime α c
  have hEcont : Continuous (gaussField α) := continuous_gaussField α hα1 hα2
  have hmap : Continuous (fun p : ℝ × Pos => p.2 - p.1 • c) := by
    have h1 : Continuous (fun p : ℝ × Pos => p.1 • c) :=
      continuous_fst.smul continuous_const
    exact continuous_snd.sub h1
  have hGcont : Continuous (fun p : ℝ × Pos => G p.1 p.2) := hEcont.comp hmap
  have hEdiff : Differentiable ℝ (gaussField α) := differentiable_gaussField α hα1 hα2
  have hGdiff : ∀ t : ℝ, Differentiable ℝ (G t) := by
    intro t
    have haff : Differentiable ℝ (fun x : Pos => x - t • c) :=
      differentiable_id.sub (differentiable_const _)
    exact hEdiff.comp haff
  have hDGfun : (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) =
      fun p : ℝ × Pos => gaussFieldDeriv α (p.2 - p.1 • c) := by
    funext p
    exact fderiv_gaussFieldTime α hα1 hα2 c p.1 p.2
  have hDGcont : Continuous (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) := by
    rw [hDGfun]
    exact (continuous_gaussFieldDeriv hα1 hα2).comp hmap
  obtain ⟨K0, hK00, hK0⟩ := exists_bound_gaussFieldDeriv hα1 hα2
  let KN : NNReal := ⟨1 + K0, by linarith⟩
  have hKb : ∀ (t : ℝ) (z : Phase),
      ‖fderiv ℝ (CoulombCutoff.vlasovField G t) z‖ ≤ (KN : ℝ) := by
    intro t z
    have h1 := CoulombCutoff.norm_fderiv_vlasovField_le (G := G) (t := t) (hGdiff t) z
    have h2 : ‖fderiv ℝ (G t) z.1‖ ≤ K0 := by
      change ‖fderiv ℝ (gaussFieldTime α c t) z.1‖ ≤ K0
      rw [fderiv_gaussFieldTime α hα1 hα2 c t z.1]
      exact hK0 _
    change ‖fderiv ℝ (CoulombCutoff.vlasovField G t) z‖ ≤ 1 + K0
    linarith
  let F0 : ℝ → Phase → Phase := CoulombCutoff.vlasovField G
  have hF0c : Continuous (Function.uncurry F0) :=
    continuous_uncurry_vlasovField (G := G) hGcont
  have hF0d : ∀ t, Differentiable ℝ (F0 t) := fun t z =>
    (CoulombCutoff.hasFDerivAt_vlasovField (G := G) (t := t)
      (hGdiff t z.1).hasFDerivAt).differentiableAt
  have hDF0 : Continuous fun p : ℝ × Phase => fderiv ℝ (F0 p.1) p.2 :=
    continuous_fderiv_vlasovField (G := G) hGdiff hDGcont
  have hLip : ∀ t, LipschitzWith KN (F0 t) := fun t =>
    CoulombCutoff.lipschitzWith_of_fderiv_bound_of_differentiable hF0d hKb t
  obtain ⟨φ, hφ⟩ := CoulombCutoff.exists_flow_of_lipschitz_timedep hF0c hLip
  have hcont_forward_all : ∀ σ : ℝ,
      ContDiff ℝ 1 (fun p : ℝ × Phase => φ p.1 σ p.2) := fun σ =>
    contDiff_timedepFlow_final hF0c hF0d hDF0 hKb hφ σ
  have hcont_backward_all : ∀ σ : ℝ,
      ContDiff ℝ 1 (fun p : ℝ × Phase => φ σ p.1 p.2) := fun σ =>
    (CoulombCutoff.hasFDerivAt_timedepFlow_initial hF0c hF0d hDF0 hKb hφ σ).1
  have hcont_forward : ContDiff ℝ 1 (fun p : ℝ × Phase => φ p.1 0 p.2) :=
    hcont_forward_all 0
  have hcont_backward : ContDiff ℝ 1 (fun p : ℝ × Phase => φ 0 p.1 p.2) :=
    hcont_backward_all 0
  let F : ℝ → Phase → Phase := fun t z => vlasovField α (gaussFlowDensity c) t z
  have hF_eq : ∀ (t : ℝ) (z : Phase), F0 t z = F t z := by
    intro t z
    simp [F0, F, CoulombCutoff.vlasovField, G, gaussFieldTime, vlasovField,
      position, velocity, rieszField_gaussFlowDensity]
  have hφF : CoulombCutoff.IsTimeDepFlow F φ := by
    refine ⟨hφ.self, fun t x s => ?_⟩
    have h := hφ.deriv t x s
    have hval : F0 s (φ s t x) = F s (φ s t x) := hF_eq s _
    rwa [hval] at h
  have hcont_forward' : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ p.1 0 p.2)
      (profileTimeInterval 1 ×ˢ (Set.univ : Set Phase)) := hcont_forward.contDiffOn
  have hcont_backward' : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ 0 p.1 p.2)
      (profileTimeInterval 1 ×ˢ (Set.univ : Set Phase)) := hcont_backward.contDiffOn
  have hderiv : ∀ t ∈ profileTimeInterval 1, ∀ s ∈ profileTimeInterval 1,
      ∀ z : Phase,
      HasDerivWithinAt (fun r : ℝ => φ r s z)
        (vlasovField α (gaussFlowDensity c) t (φ t s z))
        (profileTimeInterval 1) t := by
    intro t _ s _ z
    exact (hφF.deriv s z t).hasDerivWithinAt
  refine ⟨φ, ?_, hφF, ?_, hcont_forward_all, hcont_backward_all⟩
  · refine
    { identity := fun s _ z => hφ.self s z
      composition := fun t _ s _ r _ z =>
        (CoulombCutoff.timedepFlow_comp hF0c hLip hφ t s r z).symm
      contDiffOn := hcont_forward'
      contDiffOn_backward := hcont_backward'
      deriv := hderiv }
  · intro r s t x
    exact CoulombCutoff.timedepFlow_comp hF0c hLip hφ r s t x


/-! ## Nonzero time-translation defect at a small positive offset -/

theorem exists_gauss_defect_small_u (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ (c : Pos) (Φ : ℝ → ℝ → Phase → Phase) (u : ℝ),
      IsVlasovCharacteristicFamily α 1 (gaussFlowDensity c) Φ ∧
      CoulombCutoff.IsTimeDepFlow
        (fun t z => vlasovField α (gaussFlowDensity c) t z) Φ ∧
      (∀ r s t : ℝ, ∀ x : Phase, Φ r t x = Φ r s (Φ s t x)) ∧
      (∀ σ : ℝ, ContDiff ℝ 1 (fun p : ℝ × Phase => Φ p.1 σ p.2)) ∧
      (∀ σ : ℝ, ContDiff ℝ 1 (fun p : ℝ × Phase => Φ σ p.1 p.2)) ∧
      0 < u ∧ u < 1 ∧
      independentTimeTranslationDefect α (gaussFlowDensity c) Φ 1 0 u
        (fun _ : Fin 1 => (0 : Phase)) 0 ≠ 0 := by
  have hRiesz : IsRieszExponent α := ⟨hα1, by linarith⟩
  obtain ⟨c, hc⟩ : ∃ c : Pos, gaussFieldDeriv α 0 c ≠ 0 := by
    by_contra h
    push_neg at h
    exact gaussFieldDeriv_zero_ne α hα1 hα2 (ContinuousLinearMap.ext h)
  obtain ⟨Φ, hΦ, hΦflow, hΦcomp, hcontF, hcontB⟩ :=
    exists_gaussFlow_global α hα1 hα2 c
  let f : ℝ → Phase → ℝ := gaussFlowDensity c
  let Z : Config 1 := fun _ => (0 : Phase)
  let k : Fin 1 := ⟨0, by norm_num⟩
  let ψ : ℝ → Phase := fun r => Φ r 0 (Z k)
  let hcurve : ℝ → Pos := fun u => position (ψ u) - u • c
  have hmem0 : (0 : ℝ) ∈ profileTimeInterval 1 := by
    simp [profileTimeInterval]
  have hψ0 : ψ 0 = Z k := hΦ.identity 0 hmem0 (Z k)
  have hhcurve0 : hcurve 0 = 0 := by
    simp [hcurve, hψ0, Z, position]
  have hval0 : vlasovField α f 0 (Φ 0 0 (Z k)) = (0 : Phase) := by
    have hself : Φ 0 0 (Z k) = Z k := hΦ.identity 0 hmem0 (Z k)
    rw [hself]
    have hZk : Z k = (0 : Phase) := rfl
    rw [hZk]
    simp [vlasovField, f, position, velocity, rieszField_gaussFlowDensity,
      gaussField_zero (α := α) hRiesz]
  have hψderiv : HasDerivWithinAt ψ (0 : Phase) (profileTimeInterval 1) 0 := by
    have h : HasDerivWithinAt (fun r : ℝ => Φ r 0 (Z k))
        (vlasovField α (gaussFlowDensity c) 0 (Φ 0 0 (Z k)))
        (profileTimeInterval 1) 0 :=
      (hΦflow.deriv 0 (Z k) 0).hasDerivWithinAt
    have h' : HasDerivWithinAt ψ (vlasovField α f 0 (Φ 0 0 (Z k)))
        (profileTimeInterval 1) 0 := by simpa [ψ, f] using h
    simpa [hval0] using h'
  let posCLM : Phase →L[ℝ] Pos := ContinuousLinearMap.fst ℝ Pos Pos
  have hxderiv : HasDerivWithinAt (fun r : ℝ => position (ψ r)) (0 : Pos)
      (profileTimeInterval 1) 0 := by
    have hcomp := posCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hψderiv
    simpa [Function.comp_def, posCLM, position] using hcomp
  have hscal : HasDerivWithinAt (fun r : ℝ => r • c) c (profileTimeInterval 1) 0 := by
    have hid : HasDerivWithinAt (fun r : ℝ => r) (1 : ℝ) (profileTimeInterval 1) 0 :=
      hasDerivWithinAt_id (s := profileTimeInterval 1) (x := (0 : ℝ))
    simpa using hid.smul_const c
  have hcurvederiv : HasDerivWithinAt hcurve (-c) (profileTimeInterval 1) 0 := by
    have hstep : HasDerivWithinAt (fun u : ℝ => position (ψ u) - u • c)
        (0 - c) (profileTimeInterval 1) 0 := hxderiv.sub hscal
    have hval : (0 : Pos) - c = -c := zero_sub c
    rw [hval] at hstep
    exact hstep
  have hE0 := gaussField_hasFDerivAt hα1 hα2 (0 : Pos)
  have hE0' : HasFDerivAt (gaussField α) (gaussFieldDeriv α 0) (hcurve 0) := by
    rwa [hhcurve0]
  have hgderiv : HasDerivWithinAt (fun u : ℝ => gaussField α (hcurve u))
      ((gaussFieldDeriv α 0) (-c)) (profileTimeInterval 1) 0 :=
    hE0'.comp_hasDerivWithinAt 0 hcurvederiv
  have hgderiv' : HasDerivWithinAt (fun u : ℝ => gaussField α (hcurve u))
      (-(gaussFieldDeriv α 0 c)) (profileTimeInterval 1) 0 := by
    simpa [map_neg] using hgderiv
  have hg0 : (fun u : ℝ => gaussField α (hcurve u)) 0 = 0 := by
    simp [hhcurve0, gaussField_zero (α := α) hRiesz]
  have hnegc : (-(gaussFieldDeriv α 0 c) : Pos) ≠ 0 := neg_ne_zero.mpr hc
  have hgderiv2 : HasDerivWithinAt (fun u : ℝ => gaussField α (hcurve u))
      (-(gaussFieldDeriv α 0 c)) (Set.Icc 0 2) 0 := by
    have hset : profileTimeInterval 1 = Set.Icc 0 2 := by
      unfold profileTimeInterval
      norm_num
    rwa [hset] at hgderiv'
  obtain ⟨u, hu0, hu1, hgu⟩ :=
    exists_pos_ne_zero_of_hasDerivWithinAt_Icc
      (g := fun u : ℝ => gaussField α (hcurve u))
      (a := -(gaussFieldDeriv α 0 c)) hgderiv2 hg0 hnegc
  have hcurve_u : hcurve u = position (Φ u 0 (Z k)) - u • c := by
    simp [hcurve, ψ, zero_add]
  have hgu' : gaussField α (position (Φ u 0 (Z k)) - u • c) ≠ 0 := by
    rwa [← hcurve_u]
  have hfield0 : rieszField α f 0 (position (Z k)) = 0 := by
    have hpos : position (Z k) = 0 := rfl
    rw [hpos, rieszField_gaussFlowDensity]
    have hsub : (0 : Pos) - (0 : ℝ) • c = 0 := by simp
    rw [hsub, gaussField_zero (α := α) hRiesz]
  have hdef : independentTimeTranslationDefect α f Φ 1 0 u Z k ≠ 0 := by
    intro hzero
    have hvelZ : velocity (Z k) = 0 := rfl
    have htan : (velocity (Z k), rieszField α f 0 (position (Z k))) = (0 : Phase) := by
      ext <;> simp [hvelZ, hfield0]
    have hdef_eq : independentTimeTranslationDefect α f Φ 1 0 u Z k =
        - vlasovField α f (0 + u) (independentPath Φ 0 u (Z k)) := by
      unfold independentTimeTranslationDefect
      rw [htan, map_zero, zero_sub, zero_add]
    rw [hdef_eq, neg_eq_zero] at hzero
    have hcomp : (vlasovField α f u (Φ u 0 (Z k))).2 = 0 := by
      have h2 := congrArg (fun p : Phase => p.2) hzero
      simpa [vlasovField, independentPath, zero_add] using h2
    have hrie : (vlasovField α f u (Φ u 0 (Z k))).2 =
        gaussField α (position (Φ u 0 (Z k)) - u • c) := by
      simp [vlasovField, position, rieszField_gaussFlowDensity, f]
    exact hgu' (by rw [← hrie]; exact hcomp)
  refine ⟨c, Φ, u, hΦ, hΦflow, hΦcomp, hcontF, hcontB, hu0, hu1, ?_⟩
  simpa [f, Z, k] using hdef


/-! ## Dilation moves the small defect to offset one -/

theorem exists_defect_at_one (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase),
      IsVlasovCharacteristicFamily α 1 f Φ ∧
      CoulombCutoff.IsTimeDepFlow (fun t z => vlasovField α f t z) Φ ∧
      (∀ r s t : ℝ, ∀ x : Phase, Φ r t x = Φ r s (Φ s t x)) ∧
      (∀ σ : ℝ, ContDiff ℝ 1 (fun p : ℝ × Phase => Φ p.1 σ p.2)) ∧
      (∀ σ : ℝ, ContDiff ℝ 1 (fun p : ℝ × Phase => Φ σ p.1 p.2)) ∧
      independentTimeTranslationDefect α f Φ 1 0 1
        (fun _ : Fin 1 => (0 : Phase)) 0 ≠ 0 := by
  have hRiesz : IsRieszExponent α := ⟨hα1, by linarith⟩
  obtain ⟨c, Φ, u, hΦ, hΦflow, hΦcomp, hcontF, hcontB, hu0, hu1, hdef⟩ :=
    exists_gauss_defect_small_u α hα1 hα2
  let μ : ℝ := u ^ (2 / (α + 1))
  have hμ : 0 < μ := Real.rpow_pos_of_pos hu0 _
  have hα1ne : α + 1 ≠ 0 := by linarith
  have hlam : spDilT α μ = u := by
    unfold spDilT
    rw [show μ = u ^ (2 / (α + 1)) from rfl, ← Real.rpow_mul hu0.le]
    have hexp : 2 / (α + 1) * ((α + 1) / 2) = 1 := by
      field_simp [hα1ne]
    rw [hexp, Real.rpow_one]
  let f0 : ℝ → Phase → ℝ := gaussFlowDensity c
  let g : ℝ → Phase → ℝ := spDil α μ f0
  let Ψ : ℝ → ℝ → Phase → Phase := dilFlow α μ Φ
  let Z : Config 1 := fun _ => (0 : Phase)
  let k : Fin 1 := ⟨0, by norm_num⟩
  have hVf_old : vlasovField α f0 u (Φ u 0 (Z k)) ≠ 0 := by
    intro hzero
    apply hdef
    have hfield0 : rieszField α f0 0 (position (Z k)) = 0 := by
      have hpos : position (Z k) = 0 := rfl
      rw [hpos, rieszField_gaussFlowDensity]
      have hsub : (0 : Pos) - (0 : ℝ) • c = 0 := by simp
      rw [hsub, gaussField_zero (α := α) hRiesz]
    have hvelZ : velocity (Z k) = 0 := rfl
    have htan : (velocity (Z k), rieszField α f0 0 (position (Z k))) = (0 : Phase) := by
      ext <;> simp [hvelZ, hfield0]
    have hdef_eq : independentTimeTranslationDefect α f0 Φ 1 0 u Z k =
        - vlasovField α f0 (0 + u) (independentPath Φ 0 u (Z k)) := by
      unfold independentTimeTranslationDefect
      rw [htan, map_zero, zero_sub, zero_add]
    have hdef_orig : independentTimeTranslationDefect α (gaussFlowDensity c) Φ 1 0 u
        (fun _ : Fin 1 => (0 : Phase)) 0 =
        - vlasovField α (gaussFlowDensity c) u (Φ u 0 0) := by
      simpa [f0, Z, k, independentPath] using hdef_eq
    have hzero' : vlasovField α (gaussFlowDensity c) u (Φ u 0 0) = 0 := by
      simpa [f0, Z, k] using hzero
    rw [hdef_orig, hzero']
    simp
  have hbig0 : dilCLM μ (spDilV α μ) (Z k) = (0 : Phase) := by
    apply Prod.ext <;> simp [dilCLM, Z, k]
  have hΨ10 : Ψ 1 0 (Z k) =
      dilCLM μ⁻¹ (spDilV α μ)⁻¹ (Φ u 0 (Z k)) := by
    simp [Ψ, dilFlow, hlam, hbig0, Z, k]
  have hVg_one : vlasovField α g 1 (Ψ 1 0 (Z k)) ≠ 0 := by
    intro hzero
    have hscaled := vlasovField_spDil_eq (α := α) hμ c 1 (Φ u 0 (Z k))
    have hscaled1 : dilCLM μ⁻¹ (spDilV α μ)⁻¹
        (u • vlasovField α f0 u (Φ u 0 (Z k))) =
        vlasovField α g 1 (dilCLM μ⁻¹ (spDilV α μ)⁻¹ (Φ u 0 (Z k))) := by
      simpa [hlam, f0, g] using hscaled
    have hzero' : vlasovField α g 1
        (dilCLM μ⁻¹ (spDilV α μ)⁻¹ (Φ u 0 (Z k))) = 0 := by
      rwa [hΨ10] at hzero
    rw [← hscaled1] at hzero'
    have hinj := congrArg (dilCLM μ (spDilV α μ)) hzero'
    simp only [map_zero] at hinj
    rw [dilCLM_comp_inv hμ.ne' (spDilV_pos hμ).ne'] at hinj
    have hV0 : vlasovField α f0 u (Φ u 0 (Z k)) = 0 := by
      have := congrArg (fun y : Phase => u⁻¹ • y) hinj
      simpa [smul_smul, inv_mul_cancel₀ hu0.ne'] using this
    exact hVf_old hV0
  have hfield_g0 : rieszField α g 0 (position (Z k)) = 0 := by
    have hpos : position (Z k) = 0 := rfl
    rw [hpos]
    have h := rieszField_spDil_gaussFlowDensity (α := α) hμ c 0 (0 : Pos)
    have h' : rieszField α (spDil α μ (gaussFlowDensity c)) 0 (0 : Pos) =
        μ ^ α • gaussField α (μ • (0 : Pos) - (spDilT α μ * 0) • c) := h
    rw [show g = spDil α μ (gaussFlowDensity c) from rfl, h']
    simp [gaussField_zero (α := α) hRiesz]
  have hdef_new : independentTimeTranslationDefect α g Ψ 1 0 1 Z k ≠ 0 := by
    have hdef_eq : independentTimeTranslationDefect α g Ψ 1 0 1 Z k =
        - vlasovField α g 1 (Ψ 1 0 (Z k)) := by
      unfold independentTimeTranslationDefect
      have hvelZ : velocity (Z k) = 0 := rfl
      have htan : (velocity (Z k), rieszField α g 0 (position (Z k))) = (0 : Phase) := by
        ext <;> simp [hvelZ, hfield_g0]
      rw [htan, map_zero, zero_sub, zero_add]
      simp [independentPath]
    intro hzero
    rw [hdef_eq] at hzero
    exact hVg_one (neg_eq_zero.mp hzero)
  have hΨchar : IsVlasovCharacteristicFamily α 1 g Ψ := by
    refine
      { identity := fun s _ z => ?_
        composition := fun t _ s _ r _ z => ?_
        contDiffOn := ?_
        contDiffOn_backward := ?_
        deriv := ?_ }
    · exact dilFlow_self hμ hΦflow.self s z
    · exact (dilFlow_comp hμ hΦcomp t s r z).symm
    · exact (dilFlow_contDiff_final (α := α) (μ := μ) hcontF 0).contDiffOn
    · exact (dilFlow_contDiff_initial (α := α) (μ := μ) hcontB 0).contDiffOn
    · intro t _ s _ z
      exact (dilFlow_deriv (α := α) hμ c hΦflow t s z).hasDerivWithinAt
  have hΨflow : CoulombCutoff.IsTimeDepFlow (fun t z => vlasovField α g t z) Ψ := by
    refine ⟨fun t z => dilFlow_self hμ hΦflow.self t z, fun t x s => ?_⟩
    exact dilFlow_deriv (α := α) hμ c hΦflow s t x
  have hΨcomp : ∀ r s t : ℝ, ∀ x : Phase, Ψ r t x = Ψ r s (Ψ s t x) :=
    fun r s t x => dilFlow_comp hμ hΦcomp r s t x
  have hcontΨF : ∀ σ : ℝ, ContDiff ℝ 1 (fun p : ℝ × Phase => Ψ p.1 σ p.2) :=
    fun σ => dilFlow_contDiff_final (α := α) (μ := μ) hcontF σ
  have hcontΨB : ∀ σ : ℝ, ContDiff ℝ 1 (fun p : ℝ × Phase => Ψ σ p.1 p.2) :=
    fun σ => dilFlow_contDiff_initial (α := α) (μ := μ) hcontB σ
  refine ⟨g, Ψ, hΨchar, hΨflow, hΨcomp, hcontΨF, hcontΨB, ?_⟩
  simpa [Z, k] using hdef_new




end RieszChaos
