module

public import RieszChaos.ProofsB.VarSup.ProcessData
public import RieszChaos.Estimates.BackwardDefs
public import RieszChaos.Estimates.MidDefs
public import RieszChaos.ProofsB.MicLagTri

/-! # Analytic inputs to the subcritical mixture argument -/
@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- Identify kernels on different initial probability spaces in a single Lebesgue space. -/
noncomputable def zsbLift (u : Phase → ℝ) (K : Phase → Phase → ℝ) (p : Phase × Phase) : ℝ :=
  Real.sqrt (u p.1 * u p.2) * K p.1 p.2

/-- D-1. The comparison uses the same frame even for the varying measures. -/
def ZsbKernels (D : LinearisedData α T f) (F : ℕ → ℝ → Phase → ℝ) : Prop :=
  (∀ t ∈ profileTimeInterval T, IsHilbertSchmidt (A_t D.Ufam t) ∧
    Nonempty (HasSpectralResolution (A_t D.Ufam t))) ∧
  ∀ χ : ℝ → ℝ, SmoothCutoff χ → ∀ R : ℝ, 0 < R →
    let K := fun g => regularisedPulledBackKernel α χ R g D.Φ
    (∀ N : ℕ, 1 ≤ N → ∀ t ∈ profileTimeInterval T,
      IsHilbertSchmidtKernel (vlasovMeasure (F N) 0) (K (F N) t)) ∧
    (∀ t ∈ profileTimeInterval T, IsHilbertSchmidtKernel (vlasovMeasure f 0) (K f t)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval T,
      eLpNorm (zsbLift (F N 0) (K (F N) t) - zsbLift (f 0) (K f t)) 2 volume ≤
        ENNReal.ofReal ε

/-- The propagator is regularised in the force, with the transport frame fixed. -/
structure ZsbBackwardData (D : LinearisedData α T f) (g : ℝ → Phase → ℝ)
    (χ : ℝ → ℝ) (R : ℝ) where
  TR : ℝ → Lp ℝ 2 (vlasovMeasure g 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure g 0)
  UR : ℝ → ℝ → Lp ℝ 2 (vlasovMeasure g 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure g 0)
  prop : IsLinearisedPropagator (profileTimeInterval T)
    (regularisedPulledBackKernel α χ R g D.Φ) TR UR
  P : ℝ → ℝ → Phase → Phase → ℝ
  represents : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    RepresentsIntegralOperator (P s t) (P_R UR s t)
  symmetric : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    ∀ z w, P s t z w = P s t w z
  centred : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    IsSeparatelyCentredKernel (vlasovMeasure g 0) (P s t)
  spectral : ∀ t ∈ profileTimeInterval T, HasSpectralResolution (A_t_R UR t)

abbrev ZsbArray (D : LinearisedData α T f) (F : ℕ → ℝ → Phase → ℝ) (χ : ℝ → ℝ) :=
  ∀ R : ℝ, 0 < R → ∀ N : ℕ, 1 ≤ N → ZsbBackwardData D (F N) χ R

/-- Shared representatives for the approximation and its limit. -/
def ZsbRegular {D : LinearisedData α T f} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (P : ZsbArray D F χ) : Prop :=
  (∀ R hR N hN, ContinuousOn
    (fun p : (ℝ × ℝ) × (Phase × Phase) => (P R hR N hN).P p.1.1 p.1.2 p.2.1 p.2.2)
    ((profileTimeInterval T ×ˢ profileTimeInterval T) ×ˢ Set.univ)) ∧
  (∀ R : ℝ, ∀ hR : 0 < R, ∀ l : ℝ, 0 < l → l < 1/8 →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ profileTimeInterval T,
          ∀ t ∈ profileTimeInterval T,
          let K := (P R hR N hN).P s t
          let J := fun p : Phase × Phase => derivWithin
            (fun u => (P R hR N hN).P s u p.1 p.2) (profileTimeInterval T) t
          ContDiff ℝ 1 (Function.uncurry K) ∧ ContDiff ℝ 1 J ∧ ∀ z w,
          DifferentiableWithinAt ℝ (fun u => (P R hR N hN).P u t z w)
            (profileTimeInterval T) s ∧
          DifferentiableWithinAt ℝ (fun u => (P R hR N hN).P s u z w)
            (profileTimeInterval T) t ∧
          |K z w| + ‖fderiv ℝ (Function.uncurry K) (z,w)‖ +
            |J (z,w)| + ‖fderiv ℝ J (z,w)‖ ≤
            C * (F N 0 z)^(-(2*l)) * (F N 0 w)^(-(2*l))) ∧
  (∀ d : ℝ, 0 < d → d ≤ 2 - α → d < 1/2 → ∀ l : ℝ, 0 < l → l < 1/8 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, R ≤ 1 →
      ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ processTimeInterval T,
      ∀ t ∈ processTimeInterval T, s ≤ t → ∀ z w,
      |(P R hR N hN).P s t z w| ≤ C * R^(-1+d) *
        (F N 0 z)^(-(2*l)) * (F N 0 w)^(-(2*l))) ∧
  ∀ d : ℝ, 0 < d → d ≤ 2 - α → d < 1/2 →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, R ≤ 1 →
          ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ processTimeInterval T,
          ∀ t ∈ processTimeInterval T, s ≤ t →
          let μ := vlasovMeasure (F N) 0
          Integrable (fun p : Phase × Phase => (P R hR N hN).P s t p.1 p.2 *
            (pulledBackKernel α (F N) D.Φ s p.1 p.2 -
              regularisedPulledBackKernel α χ R (F N) D.Φ s p.1 p.2)) (μ.prod μ) ∧
          |kernelPairing (vlasovMeasure (F N) 0) ((P R hR N hN).P s t)
            (fun z w => pulledBackKernel α (F N) D.Φ s z w -
              regularisedPulledBackKernel α χ R (F N) D.Φ s z w)| ≤ C * R^(2*d)

/-- D-2 constructs a regular family for each cutoff. -/
def ZsbBackward (D : LinearisedData α T f) (F : ℕ → ℝ → Phase → ℝ) : Prop :=
  ∀ χ : ℝ → ℝ, SmoothCutoff χ → ∃ P : ZsbArray D F χ, ZsbRegular P

/-- D-1. Convergence of P includes the negative of A at s = 0. -/
def ZsbKernelLimit (D : LinearisedData α T f) (F : ℕ → ℝ → Phase → ℝ) : Prop :=
  ZsbKernels D F ∧
  ∀ χ : ℝ → ℝ, SmoothCutoff χ → ∀ P : ZsbArray D F χ, ZsbRegular P →
    ∃ Q : ∀ R : ℝ, 0 < R → ZsbBackwardData D f χ R,
    (∀ R : ℝ, ∀ hR : 0 < R, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ hN : 1 ≤ N,
      ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
        let K := fun g => bKernel (regularisedPulledBackKernel α χ R g D.Φ) t
        eLpNorm (zsbLift (F N 0) (K (F N)) - zsbLift (f 0) (K f)) 2 volume ≤ ENNReal.ofReal ε ∧
        eLpNorm (zsbLift (F N 0) ((P R hR N hN).P s t) -
          zsbLift (f 0) ((Q R hR).P s t)) 2 volume ≤ ENNReal.ofReal ε ∧
        |m (A_t_R (P R hR N hN).UR t) - m (A_t_R (Q R hR).UR t)| ≤ ε) ∧
    (∀ R : ℝ, ∀ hR : 0 < R, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ hN : 1 ≤ N,
      ∀ t ∈ processTimeInterval T, ∀ u ∈ processTimeInterval T,
      let B := P R hR N hN
      kernelHSNorm (vlasovMeasure (F N) 0) (B.P 0 t - B.P 0 u) +
        |m (A_t_R B.UR t) - m (A_t_R B.UR u)| ≤ C * |t-u|) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ hR : 0 < R,
      ∀ t ∈ processTimeInterval T,
      ∃ h : IsHilbertSchmidt (A_t_R (Q R hR).UR t - A_t D.Ufam t),
        hsNorm _ h + |m (A_t_R (Q R hR).UR t) - m (A_t D.Ufam t)| ≤ ε

/-- D-3. Average the row as well as the column. Unweighted pointwise row
bounds would discard the velocity-score weight at the fixed endpoint. -/
def ZsbShells (D : LinearisedData α T f) (F : ℕ → ℝ → Phase → ℝ) : Prop :=
  ∀ χ : ℝ → ℝ, SmoothCutoff χ → ∀ d : ℝ, 0 < d → d ≤ 2 - α → d < 1/2 →
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, 1 ≤ N → ∀ r h s : ℝ, 0 < r → r ≤ h → h ≤ h₀ → s ∈ processTimeInterval T →
      let μ := vlasovMeasure (F N) s
      let K := micTriKernel T h (shellSymmetrisedKernel α χ r (F N)) D.Φ s
      ∫⁻ p : Phase × Phase, ENNReal.ofReal (K p.1 p.2 ^ 2) ∂μ.prod μ ≤
        ENNReal.ofReal (C ^ 2 * h * r ^ (2*d))

/-- The exact subcritical microscopic input with the row law and both
kernel centrings at level N. The limit in N precedes the limit in R. -/
def ZsbMicro (α T : ℝ) (F : ℕ → ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∀ χ : ℝ → ℝ, SmoothCutoff χ →
    ∃ P : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (S N) (P N R)) ∧
      (∀ N R s, 0 < R → s ∈ Icc (0 : ℝ) T →
        MicroIntegrable T (F N) (S N) (P N R)
          (fun r z z' => bKernel (linearisedKernel α (F N)) r z z' -
            bKernel (regularisedLinearisedKernel α χ R (F N)) r z z') s) ∧
      Tendsto (fun R : ℝ => limsup
        (fun N : ℕ => microSubcriticalSupremum α T (F N) χ S P N R) atTop)
        (𝓝[>] 0) (𝓝 0)

/-- D-4. Compare up to the first upper barrier, on the initial product of the
mixture. The cutoff is held fixed while taking the large-particle limit. -/
def ZsbApprox (D : LinearisedData α T f) (F : ℕ → ℝ → Phase → ℝ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∀ χ : ℝ → ℝ, SmoothCutoff χ → ∀ P : ZsbArray D F χ, ZsbRegular P →
    ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ≥0∞, 0 < δ →
    ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ hR : 0 < R, ∀ᶠ N : ℕ in atTop, ∀ hN : 1 ≤ N,
      initialProductLaw (F N 0) N {z |
        ∃ t ∈ processTimeInterval T,
          (∀ u ∈ Ico (0 : ℝ) t, pathLogRatio (S N) (F N) (F N 0) u z < M) ∧
          ε < |pathLogRatio (S N) (F N) (F N 0) t z -
            pairKernelAverage (fun x y => -(P R hR N hN).P 0 t x y) z -
            m (A_t_R (P R hR N hN).UR t)|} ≤ δ

end RieszChaos.ProofsB
