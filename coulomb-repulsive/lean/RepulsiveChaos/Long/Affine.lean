module
public import RepulsiveChaos.Long.Affine.Defs
public import RepulsiveChaos.Long.Affine.Lower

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
  sorry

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
  sorry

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
  sorry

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
