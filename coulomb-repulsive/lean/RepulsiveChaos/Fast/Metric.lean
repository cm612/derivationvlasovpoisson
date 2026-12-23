module
public import RepulsiveChaos.Stress.Work

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

noncomputable def metricKappa (p : StressParams) : ℝ :=
  (p.N:ℝ)^(-10*(p.D+1))

noncomputable def metricRadius (p : StressParams) : ℝ :=
  (p.N:ℝ)^(4*p.D+6)

noncomputable def supportingCost {d : ℕ} (φ : Space d → ℝ)
    (center ξ : Space d) (R : ℝ) : ℝ :=
  sSup ((fun z => inner ℝ ξ z-φ z) '' Metric.closedBall center R)

noncomputable def supportGap {d : ℕ} (φ : Space d → ℝ)
    (center ξ z : Space d) (R : ℝ) : ℝ :=
  φ z+supportingCost φ center ξ R-inner ℝ ξ z

noncomputable def gapMetric {d : ℕ} (φ : Space d → ℝ)
    (center ξ z : Space d) (R κ : ℝ) : ℝ :=
  Real.sqrt (κ+supportGap φ center ξ z R)

noncomputable def metricScaleCount (R κ : ℝ) : ℕ :=
  Nat.ceil (Real.log (5*R/κ)/Real.log 2)+2

noncomputable def softmaxTest {d : ℕ} (φ : Space d → ℝ)
    (center : Space d) (R u : ℝ) (z : Space d) : ℝ :=
  u*Real.log (∫ ξ in Metric.closedBall (0:Space d) 1,
    Real.exp ((inner ℝ ξ z-supportingCost φ center ξ R)/u))

noncomputable def metricEnergy {d : ℕ} (φ : Space d → ℝ)
    (center : Space d) (R κ : ℝ) (z h : Space d) : ℝ :=
  ∑ j ∈ Finset.range (metricScaleCount R κ),
    quad (softmaxTest φ center R ((2:ℝ)^j*κ)) z h

/-- F6: normalizers, supporting costs, and soft maximum Hessians.
The ball is closed compact; all integral normalizers are strictly positive. -/
theorem softmax_test_facts {d : ℕ} (hd : 1 ≤ d) (φ : Space d → ℝ) (hφ : ConvexLip φ)
    (center : Space d) (R u : ℝ) (hR : 0 < R) (hu : 0 < u) :
    AdmissibleTest (softmaxTest φ center R u) ∧
    ∀ z : Space d,
      IntegrableOn (fun ξ : Space d =>
        Real.exp ((inner ℝ ξ z-supportingCost φ center ξ R)/u)) (Metric.closedBall 0 1) ∧
      0 < (∫ ξ in Metric.closedBall (0:Space d) 1,
        Real.exp ((inner ℝ ξ z-supportingCost φ center ξ R)/u)) := by
  sorry

/-- F6: metric lemma along AC curves specified by integral of their derivative.
At a.e. time the bound holds for every slope at once. -/
theorem convex_gap_metric (d : ℕ) (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : Space d → ℝ), ConvexLip φ →
      ∀ (center : Space d) (R κ T : ℝ), 0 < κ → κ ≤ R → 0 ≤ T →
      ∀ (Z Z' : ℝ → Space d),
      IntegrableOn Z' (Icc 0 T) → (∀ t ∈ Icc 0 T, Z t ∈ Metric.closedBall center R) →
      (∀ t ∈ Icc 0 T, Z t=Z 0+(∫ s in Icc 0 t, Z' s)) →
      (∀ᵐ t ∂(volume.restrict (Icc 0 T : Set ℝ)),
        ∀ ξ ∈ Metric.closedBall (0:Space d) 1,
          DifferentiableAt ℝ (fun u => gapMetric φ center ξ (Z u) R κ) t ∧
          |deriv (fun u => gapMetric φ center ξ (Z u) R κ) t|^2 ≤
            C*metricEnergy φ center R κ (Z t) (Z' t)) ∧
      ∀ ξ ∈ Metric.closedBall (0:Space d) 1, ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
        ENNReal.ofReal |gapMetric φ center ξ (Z b) R κ-gapMetric φ center ξ (Z a) R κ|^2 ≤
          ENNReal.ofReal (C*(b-a))*(∫⁻ t in Icc a b, ENNReal.ofReal (metricEnergy φ center R κ (Z t) (Z' t))) := by
  sorry

/-- F7: translating the ball by the initial mean removes all dependence on
absolute spatial position. Empty set gives no contributions. -/
noncomputable def frameCenter {n d : ℕ} (a : StressPaths n) (P : CoordinateProj d)
    (H : ℝ) (b : Frame) : Space (d+1) :=
  (n:ℝ)⁻¹ • ∑ i, frameZ a P H 0 b i

noncomputable def metricKinetic {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ)
    (i : Fin n) : ℝ :=
  metricEnergy φ (frameCenter a P H b) (metricRadius p) (metricKappa p)
    (frameZ a P H τ b i) (frameH a P H τ b i)

noncomputable def metricChord {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (φ : Space (d+1) → ℝ)
    (i j : Fin n) : ℝ :=
  ∫ u in Icc 0 1, metricEnergy φ (frameCenter a P H b) (metricRadius p) (metricKappa p)
    (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))
    (frameZ a P H τ b i-frameZ a P H τ b j)

noncomputable def markedWeight {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H τ : ℝ) (i j : Fin n) : ℝ :=
  if i=j then ell p H else
    if ‖scaledW a H τ i j‖ ≤ 3 then scaledForce p a H τ i j/scaledR a H τ i j else 0

/-- F7: marked kinetic/chord bound; D3a ensures J finite. -/
theorem marked_metric_bound (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    p.D=D → N₀ ≤ p.N → StressData p a → ∀ (P : CoordinateProj d) H s,
    (d=1 ∨ d=2) → speedScale p H → s ∈ Icc 0 p.T → stressJ p a s < ⊤ →
    ∀ c : FrameTests d, (∀ b ∈ c.frames, ConvexLip (c.test b)) →
    (∀ b ∈ c.frames, ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)) →
      (∀ b ∈ c.frames, ∀ τ ∈ Icc 0 (H*s), ∀ i,
        frameZ a P H τ b i ∈ Metric.closedBall (frameCenter a P H b) (metricRadius p)) ∧
      (∫ τ in Icc 0 (H*s), ∑ b ∈ c.frames, ∑ i, frameChi a H τ b i *
        (metricKinetic p a P H τ b (c.test b) i +
          ∑ j, markedWeight p a H τ i j*metricChord p a P H τ b (c.test b) i j)) ≤
        C*logScale p.N*stressJReal p a s := by
  sorry

noncomputable def trimFrames {d : ℕ} (p : StressParams) (c : FrameTests d) : FrameTests d := by
  classical
  exact ⟨c.frames.filter (fun b => ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)),c.test⟩

/-- F6: trimming far frames costs a polynomially negligible tail, using total
deep excursion count bound D2/V2. -/
theorem trim_frame_budget (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    p.D=D → N₀ ≤ p.N → StressData p a → ∀ (P : CoordinateProj d) H s rho,
    speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    ∀ c : FrameTests d, c.Valid →
      let c' := trimFrames p c
      levelBudget p a P H s rho c (fun _ _ _ => True) ≤
        levelBudget p a P H s rho c' (fun _ _ _ => True)+ENNReal.ofReal (C*ell p H*(p.k:ℝ)^2) := by
  sorry

end RepulsiveChaos
