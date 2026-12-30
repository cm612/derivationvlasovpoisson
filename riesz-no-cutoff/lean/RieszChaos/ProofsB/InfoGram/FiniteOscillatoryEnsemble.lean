module

public import RieszChaos.ProofsB.InfoGram.FiniteGridTransfer
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryParameterPhase
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryChartDatum
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatorySmoothInput
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryChartStability
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryLogLip
public import RieszChaos.ProofsB.InfoGram.FiniteBackgroundLogModulus
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryDensityOn
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryProfiles
public import RieszChaos.ProofsB.InfoGram.OscillatoryStable

/-! # The finite oscillatory product ensemble on a common physical clock -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory CoulombCutoff RieszChaos.Proofs
open scoped Topology ContDiff

set_option maxHeartbeats 1200000 in
structure FiniteOscillatoryEnsemble (M : ℕ) (T R K V L E S F₀ f₀ : ℝ) (m : ℕ→ℕ)
    (a : ℕ→ℝ) (Fflow : ∀ N : ℕ,ℝ → Config N → Config N)
    (X : DenseGridParams R m→FixedDatumRaw) (Y : ℕ→DenseGridParams R m→FixedDatumRaw) where
  Cstar : ℝ
  Cstar_pos : 0<Cstar
  finite : ∀ p,IsFiniteFixedDatum M T (X p)
  smooth : ∀ n p,IsSmoothFixedDatum T (Y n p)
  flows : ∀ p,fixedDatumFlows (X p)=Fflow
  joint : ∀ t∈fixedTimeInterval T,Continuous (fun p : DenseGridParams R m×Phase=>fixedDatumProfile (X p.1) t p.2)
  joint_approx : ∀ n t,t∈fixedTimeInterval T→
    Continuous (fun p : DenseGridParams R m×Phase=>fixedDatumProfile (Y n p.1) t p.2)
  log_error : ∀ e>0,∀ᶠ n in atTop,∀ p t,t∈fixedTimeInterval T→∀ z,
    |Real.log (fixedDatumProfile (X p) t z)-Real.log (fixedDatumProfile (Y n p) t z)|≤e
  regular : ∀ j p N t choice,1≤N→t∈fixedTimeInterval T→
    PosteriorDerivativeBounds
      ⟨fun η=>fixedDatumProfile (X (finiteGridActive j p η)) 0,
        fun n s η=>fixedQ choice (fixedDatumProfile (X (finiteGridActive j p η))) n s⟩
      (a j) N t (m j) Cstar
  regular_approx : ∀ j n p N t choice,j<n→1≤N→t∈fixedTimeInterval T→
    PosteriorDerivativeBounds
      ⟨fun η=>fixedDatumProfile (Y n (finiteGridActive j p η)) 0,
        fun N s η=>fixedQ choice (fixedDatumProfile (Y n (finiteGridActive j p η))) N s⟩
      (a j) N t (m j) Cstar
  initial_score : ∀ j n p,j<n→
    let g (η : ParameterSpace (Fintype.card {z // z∈tbCentres R (m j)})) :=
      fixedDatumProfile (Y n (finiteGridActive j p η)) 0
    ∀ η∈doubledParameterBox (a j) _,∀ i z,
      fisherScore g (a j) η z i=bumpAt (m j) (tbCen R (m j) i) z-
        ∫ w,bumpAt (m j) (tbCen R (m j) i) w*g η w
  caps : ∀ n p t,t∈fixedTimeInterval T→∀ x,
    let f := fixedDatumProfile (Y n p)
    |RieszChaos.spatialDensity f t x|≤K ∧ ‖rieszField 2 f t x‖≤K ∧
      ‖fderiv ℝ (rieszField 2 f t) x‖≤V
  scoreOsc : ∀ n p t,t∈fixedTimeInterval T→∀ z,
    ‖L⁻¹ • velocityScore (fixedDatumProfile (Y n p)) t z-Real.cos (L*(velocity z) 0) • infoGram_axis‖≤E
  scoreLip : ∀ n p t,t∈fixedTimeInterval T→∀ z w,
    ‖velocityScore (fixedDatumProfile (Y n p)) t z-velocityScore (fixedDatumProfile (Y n p)) t w‖≤S*phaseDist z w
  upper : ∀ n p z,fixedDatumProfile (Y n p) 0 z≤F₀
  lower : ∀ n p t,t∈fixedTimeInterval T→∀ z∈Metric.closedBall (0:Phase) (2*R+7),
    f₀≤fixedDatumProfile (Y n p) t z

end RieszChaos.ProofsB
