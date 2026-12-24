module
public import RepulsiveChaos.Long.Affine.Defs
public import RepulsiveChaos.Long.Affine.Lower
public import RepulsiveChaos.Long.Affine.Cost
public import RepulsiveChaos.Long.Affine.GapGroup
public import RepulsiveChaos.Long.Affine.Price
public import RepulsiveChaos.Stress.Correction

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- G9: common-law integrability and weighted group costs at one scale.
G8 gives overlap and velocity comparability; F7 gives the marked budget. -/
theorem group_cost_sum (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho →
    ∀ tests : FrameTests d, (∀ b ∈ tests.frames, ConvexLip (tests.test b)) →
      (∀ b ∈ tests.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
    ∀ j : ℤ,
      (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale=j), ∑ b ∈ tests.frames,
        groupChi p a H s fam K b*groupCost p a P H s fam K b (tests.test b)) ≤
        C*logScale p.N*stressJReal p a s := by
  obtain ⟨Ck, hCk, Nk, hk⟩ := group_kappa_sum D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Ci, hCi, Ni, hi⟩ := group_cost_integral D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Cm, hCm, Nm, hm⟩ := marked_metric_bound D hD
  obtain ⟨Cs, hCs, Ns, hsa⟩ := stress_action_bound D Delta sigma B hDelta hD hσ (by linarith) hB
  refine ⟨Ck + Ci * Cm, by positivity, max (max (max Nk Ni) Nm) Ns, ?_⟩
  intro n d p a hfix hN hsd full hfv P H s rho hd hH hs hrho hNTB fam hfam tests hconv hnorm j
  have hNk : Nk ≤ p.N := le_trans (le_max_left Nk Ni)
    (le_trans (le_max_left _ Nm) (le_trans (le_max_left _ Ns) hN))
  have hNi : Ni ≤ p.N := le_trans (le_max_right Nk Ni)
    (le_trans (le_max_left _ Nm) (le_trans (le_max_left _ Ns) hN))
  have hNm : Nm ≤ p.N := le_trans (le_max_right _ Nm) (le_trans (le_max_left _ Ns) hN)
  have hNs : Ns ≤ p.N := le_trans (le_max_right _ Ns) hN
  have hLD : LongData p a full H s rho := by
    unfold LongData; exact ⟨hsd, hfv, hH, hs, hrho, hNTB⟩
  obtain ⟨-, hJ, hkR⟩ := hsa p a hfix hNs hsd s hs
  have hMb := (hm p a hfix.1 hNm hsd P H s hd hH hs hJ tests hconv hnorm).2
  have hKb := hk p a hfix hNk full H s rho hLD fam hfam tests.frames j
  have hIb := hi p a hfix hNi full P H s rho hd hLD fam hfam tests hconv j
  have hsplit : (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), ∑ b ∈ tests.frames,
        groupChi p a H s fam K b * groupCost p a P H s fam K b (tests.test b))
      = (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), ∑ b ∈ tests.frames,
          groupChi p a H s fam K b * (((groupLabels p a H s fam K).card : ℝ) *
            (metricKappa p / heightUnit K.scale)))
        + (∑ K ∈ (groupKeys p a H s fam).filter (fun K => K.scale = j), ∑ b ∈ tests.frames,
          groupChi p a H s fam K b * ∑ i ∈ groupLabels p a H s fam K,
            ∫ t in groupInterior p a H s fam K, (metricKinetic p a P H t b (tests.test b) i +
              ∑ l, markedWeight p a H t i l * metricChord p a P H t b (tests.test b) i l)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun K _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold groupCost groupLabelCost
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
  have hS0 : (0:ℝ) ≤ stressJReal p a s := le_trans (Nat.cast_nonneg _) hkR
  have hL1 : 1 ≤ logScale p.N := one_le_logScale_of hsd.valid.1
  have hkS : Ck * (p.k:ℝ) ≤ Ck * (logScale p.N * stressJReal p a s) := by
    have h1 : (p.k:ℝ) ≤ logScale p.N * stressJReal p a s := by nlinarith
    exact mul_le_mul_of_nonneg_left h1 hCk.le
  have hIS : Ci * (∫ τ in Icc 0 (H * s), ∑ b ∈ tests.frames, ∑ i, frameChi a H τ b i *
        (metricKinetic p a P H τ b (tests.test b) i +
          ∑ l, markedWeight p a H τ i l * metricChord p a P H τ b (tests.test b) i l))
      ≤ Ci * (Cm * logScale p.N * stressJReal p a s) := mul_le_mul_of_nonneg_left hMb hCi.le
  rw [hsplit]
  have hcomb : (Ck + Ci * Cm) * logScale p.N * stressJReal p a s
      = Ck * (logScale p.N * stressJReal p a s) + Ci * (Cm * logScale p.N * stressJReal p a s) := by
    ring
  rw [hcomb]
  linarith

/-- G10: actual common barycentre inside the compact metric ball and comparison
with every supporting slope, including the supremum under incident laws. -/
theorem group_gap_bound (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B)
    (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2) →
    ∀ φ : Space (d+1) → ℝ, ConvexLip φ →
      IsProbabilityMeasure (groupObservation p a H s c fam K) ∧
      Integrable (fun z : ℝ × Fin n => frameZ a P H z.1 b z.2)
        (groupObservation p a H s c fam K) ∧
      groupBary p a P H s c fam K b ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) ∧
      (∀ i ∈ groupLabels p a H s fam K,
        let cost := C*(logScale p.N)^A*heightUnit K.scale*
          groupLabelCost p a P H s fam K b φ i
        (∀ t ∈ groupInterior p a H s fam K, ∀ ξ ∈ groupSlopes p a P H s c fam K b φ,
          supportGap φ (frameCenter a P H b) ξ (frameZ a P H t b i) (metricRadius p) ≤ cost) ∧
        ∀ z ∈ groupTentPoints p a H s fam K,
          (∫⁻ y, ENNReal.ofReal (sSup ((fun ξ => supportGap φ (frameCenter a P H b) ξ
            (frameZ a P H y.1 b y.2) (metricRadius p)) '' groupSlopes p a P H s c fam K b φ))
              ∂normalizedObservation p a H s z.2 c z.1) ≤ ENNReal.ofReal cost) := by
  obtain ⟨C7, A7, hC7, hA7, N7, hG7⟩ := gap_group_slopes D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨C8, A8, hC8, hA8, N8, hG8⟩ := gap_sup_integral D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨N1, hG1⟩ := groupObservation_facts D Delta sigma B c hD hDelta hσ hσ' hB hc
  obtain ⟨Nm, hmark⟩ := marked_ball_membership D hD
  refine ⟨max C7 C8, max A7 A8, lt_of_lt_of_le hC7 (le_max_left _ _),
    le_trans hA7 (le_max_left _ _), max (max (max N7 N8) N1) Nm, ?_⟩
  intro n d p a hfix hN hsd full hfv P H s rho hd hH hs hrho hNTB fam hfam hobs K hK b hb φ hφ
  have hN7p : N7 ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left N7 N8) (le_max_left _ N1)) (le_max_left _ Nm)) hN
  have hN8p : N8 ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right N7 N8) (le_max_left _ N1)) (le_max_left _ Nm)) hN
  have hN1p : N1 ≤ p.N := le_trans (le_trans (le_max_right _ N1) (le_max_left _ Nm)) hN
  have hNmp : Nm ≤ p.N := le_trans (le_max_right _ Nm) hN
  have hLD : LongData p a full H s rho := by
    unfold LongData; exact ⟨hsd, hfv, hH, hs, hrho, hNTB⟩
  have hL1 : 1 ≤ logScale p.N := one_le_logScale_of hsd.valid.1
  have hH0 : 0 < H := speedScale_pos hH
  obtain ⟨hprob, hintZ⟩ := hG1 p a hfix hN1p full P H s rho hLD fam hfam hobs K hK b
  haveI := hprob
  have hball := hmark p a hfix.1 hNmp hsd P H s hH hs b hb
  have hae := groupObservation_ae_ball p a P H s c fam K b hsd hH0 hs hprob hball
  have hbary : groupBary p a P H s c fam K b ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p) := by
    unfold groupBary
    exact integral_mem_closedBall (groupObservation p a H s c fam K) (fun z => frameZ a P H z.1 b z.2)
      hintZ (frameCenter a P H b) (metricRadius p) hae
  have hIm : MeasurableSet (groupInterior p a H s fam K) := by
    unfold groupInterior; exact measurableSet_Icc
  have hκ : 0 ≤ metricKappa p := by
    obtain ⟨hκpos, -⟩ := frameKappa_le_radius p hsd.valid
    exact hκpos.le
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  refine ⟨hprob, hintZ, hbary, ?_⟩
  intro i hi
  dsimp only
  have hG0 := groupLabelCost_nonneg p a P H s fam K b φ hφ i hsd hH0 hIm hκ hU
  refine ⟨fun t ht ξ hξ => ?_, fun z hz => ?_⟩
  · exact le_trans (hG7 p a hfix hN7p full P H s rho hd hLD fam hfam hobs K hK b hb φ hφ i hi t ht ξ hξ)
      (cost_mono_aux C7 (max C7 C8) A7 (max A7 A8) (logScale p.N) (heightUnit K.scale)
        (groupLabelCost p a P H s fam K b φ i) (le_max_left _ _) hC7.le (le_max_left _ _) hL1 hU.le hG0)
  · exact le_trans (hG8 p a hfix hN8p full P H s rho hd hLD fam hfam hobs K hK b hb φ hφ i hi z hz)
      (ENNReal.ofReal_le_ofReal (cost_mono_aux C8 (max C7 C8) A8 (max A7 A8) (logScale p.N) (heightUnit K.scale)
        (groupLabelCost p a P H s fam K b φ i) (le_max_right _ _) hC8.le (le_max_right _ _) hL1 hU.le hG0))

/-- G11: supporting-slope widths and determinant price for one group.
G10 supplies the uniform gaps; X5 supplies determinant-width inequality.
log losses reflect the lower chord radius c eta^(1/sigma). -/
theorem group_width_price (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B)
    (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ (P : CoordinateProj 2) H s rho,
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ K ∈ groupKeys p a H s fam, ∀ φ : Space 3 → ℝ, ConvexLip φ →
      let b := assignedFrame p a H s fam K
      let slopes := groupSlopes p a P H s c fam K b φ
      let U := heightUnit K.scale
      let m := ((groupLabels p a H s fam K).card:ℝ)
      let A_G := groupCost p a P H s fam K b φ
      width slopes (groupTimeRow p a P H s fam K b) ≤ C*(logScale p.N)^A*U*A_G/m ∧
      (∑ q ∈ groupCentres p a H s fam K, (
        incidentWidth P slopes (incomingLaw p a H s c (fam.centre q))+
        incidentWidth P slopes (outgoingLaw p a H s c (fam.centre q)))) ≤
          C*(logScale p.N)^A*U*m*A_G ∧
      (ell p H*(volume slopes).toReal*(groupPlaneSum p a P H s c fam K)^2)^(1/3:ℝ) ≤
        C*(logScale p.N)^A*A_G := by
  exact group_width_price_w D Delta sigma B c hD hDelta hσ hσ' hB hc

/-- G11: atomic allocation over group barycentres in each assigned frame (X1,
including coincident sites), then sum scales and three planes. -/
theorem long_angle_bound (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B)
    (hc : 0 < c) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
      ell p H*(∑ q, angleCost p a H s c (fam.centre q)) ≤
        C*(logScale p.N)^A*Real.sqrt (ell p H)*(stressJReal p a s)^(3/2:ℝ) := by
  sorry

/-- G12: gradient changes via common supporting slopes and common link chord,
followed by G4 discarded budgets. This is V:affineprices exactly. -/
theorem long_passage_bound (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests (fun i _ e => longPassage p a H s i e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*
        (Real.sqrt (ell p H)*(stressJReal p a s)^(3/2:ℝ)+ell p H*(stressJReal p a s)^2)) := by
  sorry

end RepulsiveChaos
