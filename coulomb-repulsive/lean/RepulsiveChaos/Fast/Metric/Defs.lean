module
public import RepulsiveChaos.Stress.Work

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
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

noncomputable def trimFrames {d : ℕ} (p : StressParams) (c : FrameTests d) : FrameTests d := by
  classical
  exact ⟨c.frames.filter (fun b => ‖frameVec b‖ ≤ (p.N:ℝ)^(p.D+2)),c.test⟩

end RepulsiveChaos
