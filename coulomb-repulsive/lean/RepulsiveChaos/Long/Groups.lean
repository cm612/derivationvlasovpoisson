module
public import RepulsiveChaos.Long.GroupDefs
public import RepulsiveChaos.Long.Chains.Family
public import RepulsiveChaos.Long.Chains.Laws
public import RepulsiveChaos.Long.Group.Centres
public import RepulsiveChaos.Long.Group.Velocity
public import RepulsiveChaos.Long.Group.Observer

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- G6: finite deterministic chain of centers for each clean long passage, with
a predecessor recorded at links. No selection over random data. -/
theorem finite_centre_chains {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1) :
    ∃ fam : CentreFamily n, fam.Valid p a H s rho := by
  exact finite_centre_chains_assembly p a ha H s rho hH hs hrho

/-- G6: normalization (G6/observation_normalization) and support imply
genuine probability directions of unit length. -/
theorem direction_law_facts {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s t c : ℝ) (i : Fin n) (ha : StressData p a) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T)
    (hprob : IsProbabilityMeasure (normalizedObservation p a H s t c i))
    (hsupp : normalizedObservation p a H s t c i (observationFilter p a H s t c i)ᶜ=0) :
    IsProbabilityMeasure (directionLaw p a H s t c i) ∧
    (∀ᵐ v ∂directionLaw p a H s t c i, ‖v‖=1) := by
  exact direction_law_facts_assembly p a H s t c i ha hH hs hprob hsupp

/-- G6: chain triangle inequality in rank-one projection metric (X5).
G6 normalization supplies each incident probability. -/
theorem direction_chain_bound {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s rho c : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (fam : CentreFamily n) (hfam : fam.Valid p a H s rho)
    (hprob : ∀ q, IsProbabilityMeasure (normalizedObservation p a H s
      (fam.centre q).time c (fam.centre q).anchor) ∧
      normalizedObservation p a H s (fam.centre q).time c (fam.centre q).anchor
        (observationFilter p a H s (fam.centre q).time c (fam.centre q).anchor)ᶜ=0)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i < j)
    (he : retainedExcursion a H s rho i j e) (hl : longPassage p a H s i e)
    (hc : cleanLong p a H s i j e) :
    excursionDirection a H i j e ≤
      ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e),
        angleCost p a H s c (fam.centre q) := by
  exact direction_chain_bound_assembly p a ha H s rho c hH hs fam hfam hprob i j e hij he hl hc

/-- G7: group incidence/overlap and mark diameter at midpoint. -/
theorem group_midpoint_facts (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    (∀ K ∈ groupKeys p a H s fam,
      let U := heightUnit K.scale
      let t := longCellMid U K.cell
      let labels := groupLabels p a H s fam K
      labels.Nonempty ∧
      (∀ i ∈ labels, ∀ j ∈ labels, scaledR a H t i j+U*‖scaledW a H t i j‖ ≤ C) ∧
      (∀ i ∈ labels, ((groupCentres p a H s fam K).filter (fun q =>
        (fam.centre q).anchor=i ∨ (fam.centre q).companion=i)).card ≤ 4*labels.card)) ∧
    ∀ jScale cCell (i : Fin n),
      (((groupKeys p a H s fam).filter (fun K =>
        K.scale=jScale ∧ K.cell=cCell ∧ i ∈ groupLabels p a H s fam K)).card:ℝ) ≤ C := by
  obtain ⟨Cd, hCd, N0d, hdiam⟩ := group_diameter_assembly D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Co, hCo, N0o, hover⟩ := group_overlap_assembly D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨max Cd Co, lt_of_lt_of_le hCd (le_max_left _ _), max N0d N0o, ?_⟩
  intro n p a hfix hN hsd full hfv H s rho hspeed hs hrho hNTB fam hfam
  have hL : StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧
      rho ∈ Icc (1/2:ℝ) 1 ∧ negativeTentBudget p a full H s rho :=
    ⟨hsd, hfv, hspeed, hs, hrho, hNTB⟩
  have hN1 : N0d ≤ p.N := le_trans (le_max_left _ _) hN
  have hN2 : N0o ≤ p.N := le_trans (le_max_right _ _) hN
  refine ⟨?_, ?_⟩
  · intro K hK
    obtain ⟨hne, hb⟩ := hdiam p a hfix hN1 full H s rho hL fam hfam K hK
    intro U t labels
    refine ⟨hne, fun i hi j hj => le_trans (hb i hi j hj) (le_max_left _ _), ?_⟩
    intro i hi
    exact group_incidence_assembly p a full H s rho hL fam hfam K i hi
  · intro jScale cCell i
    exact (hover p a hfix hN2 full H s rho hL fam hfam jScale cCell i).trans (le_max_right _ _)

/-- G8: predecessor tents, common base, relative position/speed and mass bound
III:V:nG, and small velocity variation on the interior. -/
theorem group_tent_facts (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      let U := heightUnit K.scale
      let t := longCellMid U K.cell
      let labels := groupLabels p a H s fam K
      let base := groupBase p a H s fam K
      let inner := groupInterior p a H s fam K
      base=Icc (groupLo p a H s fam K) (groupHi p a H s fam K) ∧
      Icc (t-3*U/4) (t+3*U/4) ⊆ base ∧ base ⊆ Icc (t-3*U) (t+3*U) ∧
      base ⊆ Icc 0 (H*s) ∧ Icc (t-U/2) (t+U/2) ⊆ inner ∧
      (∀ i ∈ labels, ∀ j ∈ labels, ∀ u ∈ base,
        scaledR a H u i j+groupDepth p a H s fam K u*‖scaledW a H u i j‖ ≤ C) ∧
      (∀ i ∈ labels,
        ell p H*(∫ u in base, groupDepth p a H s fam K u*(1+localCountM a H u i)) ≤ C*tentEta p) ∧
      ell p H*U^2*labels.card ≤ C*tentEta p ∧
      ∀ i ∈ labels, ∀ u ∈ inner, ‖scaledV a H u i-scaledV a H t i‖ ≤ C := by
  obtain ⟨C6, hC6, N6, h6⟩ := group_pair_comparison D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨C7, hC7, N7, h7⟩ := group_mass_facts D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨C9, hC9, N9, h9⟩ := group_velocity_facts D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨N5, h5⟩ := group_inner_contains D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨C6 + C7 + C9, by linarith, max (max (max N6 N7) (max N9 N5)) 2, ?_⟩
  intro n p a hfix hN hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN6, hN7⟩, hN9, hN5⟩, hN2⟩ := hN
  have hN2r : (2:ℝ) ≤ p.N := by exact_mod_cast hN2
  have hL0 : 0 ≤ logScale p.N := by
    unfold logScale
    exact Real.log_nonneg (by linarith)
  have hT : 0 ≤ tentEta p := by
    unfold tentEta
    exact Real.rpow_nonneg hL0 _
  obtain ⟨hbase, hlo1, hhi1, hlo3, hhi3, hsub0⟩ :=
    group_base_bounds p a hsd H s rho hspeed hs0 fam hfam K hK
  dsimp only
  refine ⟨hbase, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hbase]
    exact Set.Icc_subset_Icc (by linarith) (by linarith) hx
  · rw [hbase]
    exact Set.Icc_subset_Icc hlo3 hhi3
  · rw [hbase]
    exact hsub0
  · exact h5 p a hfix hN5 full H s rho ⟨hsd, hfv, hspeed, hs0, hrho, hNTB⟩ fam hfam K hK
  · intro i hi j hj u hu
    exact (h6 p a hfix hN6 hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK i hi j hj u hu).trans
      (by linarith)
  · intro i hi
    exact ((h7 p a hfix hN7 hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK).1 i hi).trans
      (mul_le_mul_of_nonneg_right (by linarith) hT)
  · exact ((h7 p a hfix hN7 hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK).2).trans
      (mul_le_mul_of_nonneg_right (by linarith) hT)
  · intro i hi u hu
    exact (h9 p a hfix hN9 hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK i hi u hu).trans
      (by linarith)

/-- G9: observation law domination for every group member and every tent
including predecessors. G5–G6 supply positive normalized observation mass. -/
theorem group_observer_bound (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B)
    (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    (∀ q, let z := fam.centre q
      observations p a H s z.time z.anchor {y | scaledR a H y.1 z.anchor y.2 ≤ observationRadius p c} ≤
        ENNReal.ofReal obsKappa) →
    ∀ K ∈ groupKeys p a H s fam, ∀ z ∈ groupTentPoints p a H s fam K,
      ∀ i ∈ groupLabels p a H s fam K,
      normalizedObservation p a H s z.2 c z.1 ≤
        ((observationBase n).restrict (groupInterior p a H s fam K ×ˢ univ)).withDensity
          (fun y => ENNReal.ofReal (C*heightUnit K.scale/tentEta p*
            markedWeight p a H y.1 i y.2)) := by
  obtain ⟨C3, hC3, N3, h3⟩ := observer_density_pointwise D Delta sigma B c hD hDelta hσ hσ' hB
  obtain ⟨N2, h2⟩ := observer_support_interior D Delta sigma B c hD hDelta hσ hσ' hB
  obtain ⟨Nt, ht⟩ := tent_point_mass D Delta sigma B c hD hDelta hσ hσ' hB hc
  have hκ : 0 < obsKappa := by unfold obsKappa longTheta; norm_num
  refine ⟨C3 / (5 * obsKappa), div_pos hC3 (by linarith), max (max N3 N2) Nt, ?_⟩
  intro n p a hfix hN hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam hball K hK z hz i hi
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN3, hN2⟩, hNt⟩ := hN
  have hL : StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧
      rho ∈ Icc (1/2:ℝ) 1 ∧ negativeTentBudget p a full H s rho :=
    ⟨hsd, hfv, hspeed, hs0, hrho, hNTB⟩
  have hsupp := h2 p a hfix hN2 full H s rho hL fam hfam K hK z hz
  have hFm : MeasurableSet (observationFilter p a H s z.2 c z.1) :=
    norm_meas_filter hsd H s z.2 c (speed_pos hspeed) hs0 z.1
  have hSm : MeasurableSet (groupInterior p a H s fam K ×ˢ (univ : Set (Fin n))) := by
    unfold groupInterior
    exact measurableSet_Icc.prod MeasurableSet.univ
  have hmass := ht p a hfix hNt hsd H s rho hspeed hs0 hrho fam hfam hball K hK z hz
  have hm : normalizedObservation p a H s z.2 c z.1 =
      (((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) univ)⁻¹ •
        (((observationBase n).restrict (observationFilter p a H s z.2 c z.1)).withDensity
          (fun y => ENNReal.ofReal (observationDensity p a H s z.2 z.1 y))) := by
    dsimp only [normalizedObservation]
    rw [observations, MeasureTheory.restrict_withDensity hFm]
  have hc0 : ENNReal.ofReal (5*obsKappa) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hc0' : ENNReal.ofReal (5*obsKappa) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcle : ENNReal.ofReal (5*obsKappa) ≤
      ((observations p a H s z.2 z.1).restrict (observationFilter p a H s z.2 c z.1)) univ := by
    rw [Measure.restrict_apply_univ]
    exact hmass
  have h5 : (5*obsKappa) ≠ 0 := ne_of_gt (by linarith)
  have hgf : ∀ y ∈ observationFilter p a H s z.2 c z.1,
      ENNReal.ofReal (observationDensity p a H s z.2 z.1 y) ≤
        ENNReal.ofReal (5*obsKappa) * ENNReal.ofReal (C3 / (5*obsKappa) * heightUnit K.scale /
          tentEta p * markedWeight p a H y.1 i y.2) := by
    intro y hy
    have hyS := hsupp hy
    have hy1 : y.1 ∈ groupInterior p a H s fam K := hyS.1
    have hd : observationDensity p a H s z.2 z.1 y = ell p H / tentEta p *
        tent z.2 (tentHeight p a H s z.2 z.1) y.1 * (1 + scaledR a H y.1 z.1 y.2) ^ (-3:ℝ) := by
      unfold observationDensity
      rw [if_pos ⟨hy.1, hy.2.1⟩]
    have hb := h3 p a hfix hN3 full H s rho hL fam hfam K hK z hz i hi y hy hy1
    rw [hd, ← ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ 5*obsKappa)]
    apply ENNReal.ofReal_le_ofReal
    calc _ ≤ C3 * heightUnit K.scale / tentEta p * markedWeight p a H y.1 i y.2 := hb
      _ = 5*obsKappa * (C3 / (5*obsKappa) * heightUnit K.scale / tentEta p *
            markedWeight p a H y.1 i y.2) := by field_simp
  exact withDensity_dominated (observationBase n) hFm hSm hsupp
    (fun y => ENNReal.ofReal (observationDensity p a H s z.2 z.1 y))
    (fun y => ENNReal.ofReal (C3 / (5*obsKappa) * heightUnit K.scale / tentEta p *
      markedWeight p a H y.1 i y.2))
    hc0 hc0' hgf _ _ hcle hm

end RepulsiveChaos
