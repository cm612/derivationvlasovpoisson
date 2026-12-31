module

public import RieszChaos.ProofsB.ZeroSub.ZsbLayers
public import RieszChaos.ProofsB.ZeroSub.ZsbSource
public import RieszChaos.ProofsB.VarSup.ProcessSweep
public import RieszChaos.ProofsB.VarSup.ProcessPairEnvelope
public import RieszChaos.ProofsB.Zero.ZplSource
public import RieszChaos.Proofs.BeApply
public import RieszChaos.Proofs.BeKernel
public import RieszChaos.Estimates.BackwardDefs
public import RieszChaos.Infra.Asymptotics

/-! # Skeleton of the decomposition of `ZsbApprox` (TeX L2072–2147, eq:approx)

The definitions; the lemmas are proved in `Zsp1…` to `Zsp14…`. -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-! ## Definitions -/

/-- The physical representative `P_{s,t}(Φ_{0,s}x, Φ_{0,s}y)` of the backward kernel. -/
noncomputable def zspPhys (D : LinearisedData α T f) (P : ZsbArray D F χ) (R : ℝ) (hR : 0 < R)
    (N : ℕ) (hN : 1 ≤ N) (s t : ℝ) (x y : Phase) : ℝ :=
  (P R hR N hN).P s t (D.Φ 0 s x) (D.Φ 0 s y)

/-- The initial-time derivative `∂_s P_{s,t} = -b^R_s + T^*P + P T` (pulled-back variables). -/
noncomputable def zspG (D : LinearisedData α T f) (P : ZsbArray D F χ) (R : ℝ) (hR : 0 < R)
    (N : ℕ) (hN : 1 ≤ N) (s t : ℝ) (z w : Phase) : ℝ :=
  let K := regularisedPulledBackKernel α χ R (F N) D.Φ s
  (∫ u, K u z * (P R hR N hN).P s t u w ∂(vlasovMeasure (F N) 0))
    + (∫ u, K u w * (P R hR N hN).P s t u z ∂(vlasovMeasure (F N) 0))
    - (K z w + K w z)

/-- The single-particle score–field average. -/
noncomputable def zspSelf (α : ℝ) (g : ℝ → Phase → ℝ) (s : ℝ) {N : ℕ} (z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, inner ℝ (velocityScore g s (z i)) (rieszField α g s (position (z i)))

/-- The microscopic residual, centred at level `N`. -/
noncomputable def zspMicro (α T : ℝ) (g : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (R : ℝ) {N : ℕ}
    (S : ℝ → Config N → Config N) (C : ConfigObservable N) (s : ℝ) (z : Config N) : ℝ :=
  particleTransportDerivative T S C s z +
    pairKernelAverage (fun x y => bKernel (linearisedKernel α g) s x y -
      bKernel (regularisedLinearisedKernel α χ R g) s x y) z

/-- True minus regularised generator pairing. -/
noncomputable def zspPairing (D : LinearisedData α T f) (P : ZsbArray D F χ) (R : ℝ) (hR : 0 < R)
    (N : ℕ) (hN : 1 ≤ N) (s t : ℝ) : ℝ :=
  kernelPairing (vlasovMeasure (F N) 0) ((P R hR N hN).P s t) (pulledBackKernel α (F N) D.Φ s) -
    kernelPairing (vlasovMeasure (F N) 0) ((P R hR N hN).P s t)
      (regularisedPulledBackKernel α χ R (F N) D.Φ s)

/-- The quadratic kernel `P(T^R - T) + (T^R - T)^* P` under the law at level `N`. -/
noncomputable def zspQuad (D : LinearisedData α T f) (P : ZsbArray D F χ) (R : ℝ) (hR : 0 < R)
    (N : ℕ) (hN : 1 ≤ N) (s t : ℝ) (z z' : Phase) : ℝ :=
  let μ := vlasovMeasure (F N) s
  let K := zspPhys D P R hR N hN s t
  let Q := fun a b => regularisedLinearisedKernel α χ R (F N) s a b -
    linearisedKernel α (F N) s a b
  kernelComposition μ K Q z z' + kernelComposition μ (transposedKernel Q) K z z'

/-- The second field mismatch: the backward kernel is transported by the field of `f`,
the static identity uses the field of `F N`. -/
noncomputable def zspMism (D : LinearisedData α T f) (P : ZsbArray D F χ) (R : ℝ) (hR : 0 < R)
    (N : ℕ) (hN : 1 ≤ N) (s t : ℝ) (z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then
    fderiv ℝ (fun p : Phase × Phase => zspPhys D P R hR N hN s t p.1 p.2) (z i, z j)
      ((0, rieszField α (F N) s (position (z i)) - rieszField α f s (position (z i))),
       (0, rieszField α (F N) s (position (z j)) - rieszField α f s (position (z j))))
  else 0

/-- The corrected likelihood on the segment ending at `t`. -/
noncomputable def zspF (D : LinearisedData α T f) (P : ZsbArray D F χ) (R : ℝ) (hR : 0 < R)
    (N : ℕ) (hN : 1 ≤ N) (S : ℝ → Config N → Config N) (C : ConfigObservable N)
    (t s : ℝ) (z : Config N) : ℝ :=
  pathLogRatio S (F N) (F N 0) s z - C s (S s z) -
    pairKernelAverage (zspPhys D P R hR N hN s t) (S s z) +
      RieszChaos.m (-P_R (P R hR N hN).UR s t)

/-- The derivative of `zspF` along the flow (evaluated at the configuration at time `s`). -/
noncomputable def zspError (D : LinearisedData α T f) (P : ZsbArray D F χ) (R : ℝ) (hR : 0 < R)
    (N : ℕ) (hN : 1 ≤ N) (S : ℝ → Config N → Config N) (C : ConfigObservable N)
    (s t : ℝ) (y : Config N) : ℝ :=
  zspSelf α (F N) s y + zsbExtra α (rieszField α f) (F N) s y
    - zspMicro α T (F N) χ R S C s y + zspPairing D P R hR N hN s t
    - pairKernelAverage (zspQuad D P R hR N hN s t) y
    - beErr α (F N) s (zspPhys D P R hR N hN s t) N y - zspMism D P R hR N hN s t y

/-! ## Interfaces between the lemmas -/

/-- L1: the frame of `f` transports `F N`, and weighted spatial marginals are uniform. -/
structure ZspBasic (D : LinearisedData α T f) (F : ℕ → ℝ → Phase → ℝ) : Prop where
  density : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval T, ∀ z,
    F N s z = F N 0 (D.Φ 0 s z)
  push : ∀ N : ℕ, 1 ≤ N → ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    MeasurePreserving (D.Φ t s) (vlasovMeasure (F N) s) (vlasovMeasure (F N) t)
  deriv : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T,
    ContDiff ℝ 1 (D.Φ 0 s) ∧ ∀ z, ‖fderiv ℝ (D.Φ 0 s) z‖ ≤ M
  weight : ∀ p : ℝ, 0 ≤ p → p < 1 → ∃ c : ℝ≥0∞, c < ⊤ ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ s ∈ profileTimeInterval T,
      (∫⁻ w, ENNReal.ofReal (F N s w ^ (-p)) ∂vlasovMeasure (F N) s) ≤ c ∧
      ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
        (∫⁻ w, ENNReal.ofReal (F N s w ^ (-p)) * g (x - w.1) ∂vlasovMeasure (F N) s) ≤
          c * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y)

/-- L2: the backward equation in the initial time and integrability of the pairings. -/
def ZspBack (D : LinearisedData α T f) (P : ZsbArray D F χ) : Prop :=
  ∀ R : ℝ, ∀ hR : 0 < R, ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ t ∈ profileTimeInterval T,
    (∀ z w, (P R hR N hN).P t t z w = 0) ∧
    ContinuousOn (fun p : ℝ × (Phase × Phase) => zspG D P R hR N hN p.1 t p.2.1 p.2.2)
      (profileTimeInterval T ×ˢ Set.univ) ∧
    ∀ s ∈ profileTimeInterval T,
      (∀ z w, HasDerivWithinAt (fun r => (P R hR N hN).P r t z w)
        (zspG D P R hR N hN s t z w) (profileTimeInterval T) s) ∧
      Integrable (fun p : Phase × Phase => (P R hR N hN).P s t p.1 p.2 *
          pulledBackKernel α (F N) D.Φ s p.1 p.2)
        ((vlasovMeasure (F N) 0).prod (vlasovMeasure (F N) 0)) ∧
      Integrable (fun p : Phase × Phase => (P R hR N hN).P s t p.1 p.2 *
          regularisedPulledBackKernel α χ R (F N) D.Φ s p.1 p.2)
        ((vlasovMeasure (F N) 0).prod (vlasovMeasure (F N) 0))

/-- L3: the trace-log. -/
def ZspTrace (D : LinearisedData α T f) (P : ZsbArray D F χ) : Prop :=
  ∀ R : ℝ, ∀ hR : 0 < R, ∀ N : ℕ, ∀ hN : 1 ≤ N,
    ContinuousOn (fun t => RieszChaos.m (A_t_R (P R hR N hN).UR t)) (processTimeInterval T) ∧
    ∀ t ∈ processTimeInterval T,
    ContinuousOn (fun s => RieszChaos.m (-P_R (P R hR N hN).UR s t)) (Icc 0 t) ∧
    (∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt (fun r => RieszChaos.m (-P_R (P R hR N hN).UR r t))
      (-kernelPairing (vlasovMeasure (F N) 0) ((P R hR N hN).P s t)
        (regularisedPulledBackKernel α χ R (F N) D.Φ s)) s) ∧
    RieszChaos.m (-P_R (P R hR N hN).UR t t) = 0

/-- L4: uniform Hilbert–Schmidt Lipschitz bound in the terminal time. -/
def ZspPLip (D : LinearisedData α T f) (P : ZsbArray D F χ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R, R ≤ 1 → ∀ N : ℕ, ∀ hN : 1 ≤ N,
    ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
    let H := fun z w => (P R hR N hN).P s t z w - (P R hR N hN).P s u z w
    let μ := vlasovMeasure (F N) 0
    MemLp (Function.uncurry H) 2 (μ.prod μ) ∧
      (∫ p, (H p.1 p.2) ^ 2 ∂μ.prod μ) ≤ (C / R * dist t u) ^ 2

/-- L6: derivative of the backward pair observable along the particle flow. -/
def ZspResidual (D : LinearisedData α T f) (P : ZsbArray D F χ)
    (S : (N : ℕ) → ℝ → Config N → Config N) : Prop :=
  ∀ R : ℝ, ∀ hR : 0 < R, ∀ N : ℕ, ∀ hN : 1 ≤ N, ∀ s ∈ Ioo (0 : ℝ) T,
    ∀ t ∈ processTimeInterval T, ∀ y : Config N, IsCollisionFree y →
    HasDerivAt (fun r => pairKernelAverage (zspPhys D P R hR N hN r t) (S N (r - s) y))
      (beErr α (F N) s (zspPhys D P R hR N hN s t) N y
        - pairKernelAverage (bKernel (regularisedLinearisedKernel α χ R (F N)) s) y
        - kernelPairing (vlasovMeasure (F N) 0) ((P R hR N hN).P s t)
            (pulledBackKernel α (F N) D.Φ s)
        + pairKernelAverage (zspQuad D P R hR N hN s t) y
        + zspMism D P R hR N hN s t y) s

/-- L9: identities of the static estimate (velocity integration by parts and centring). -/
def ZspStaticIbp (α T : ℝ) (F : ℕ → ℝ → Phase → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ processTimeInterval T, ∀ Q : Phase → Phase → ℝ,
    ∀ W : ℝ, 0 ≤ W → (∀ z z', Q z z' = Q z' z) →
    ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) →
    (∀ z z', |Q z z'| ≤ W ∧ ‖beG Q z z'‖ ≤ W) →
    (∀ z, ∫ z', Q z z' ∂(vlasovMeasure (F N) s) = 0) →
    let μ := vlasovMeasure (F N) s
    let K := linearisedKernel α (F N) s
    (∀ x, ∫ y, beG Q x y ∂μ = 0) ∧
    Integrable (fun q : Phase × Phase => Q q.1 q.2 * K q.1 q.2) (μ.prod μ) ∧
    (∫ q, inner ℝ (beG Q q.1 q.2) (rieszKernel α (q.1.1 - q.2.1)) ∂(μ.prod μ)
      = -∫ p, Q p.1 p.2 * K p.1 p.2 ∂(μ.prod μ)) ∧
    (∀ z z', ∫ w, inner ℝ (beG Q w z)
        (rieszKernel α (w.1 - z'.1) - rieszField α (F N) s w.1) ∂μ
      = -∫ w, Q z w * K w z' ∂μ) ∧
    (∀ x, ∫ y, ∫ w, Q x w * K w y ∂μ ∂μ = 0) ∧
    (∀ y, ∫ x, ∫ w, Q x w * K w y ∂μ ∂μ = 0) ∧
    (∀ x y, |∫ w, Q x w * K w y ∂μ| ≤ M * W) ∧
    |∫ p, Q p.1 p.2 * K p.1 p.2 ∂(μ.prod μ)| ≤ M * W

/-- L10: static estimate for kernels bounded together with their velocity gradient. -/
def ZspStaticBdd (α T : ℝ) (F : ℕ → ℝ → Phase → ℝ) : Prop :=
  ∃ C' : ℝ, 0 ≤ C' ∧ ∀ N : ℕ, 1 ≤ N → ∀ s ∈ processTimeInterval T, ∀ Q : Phase → Phase → ℝ,
    ∀ W : ℝ, 0 ≤ W → (∀ z z', Q z z' = Q z' z) →
    ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) →
    (∀ z z', |Q z z'| ≤ W ∧ ‖beG Q z z'‖ ≤ W) →
    (∀ z, ∫ z', Q z z' ∂(vlasovMeasure (F N) s) = 0) →
    ∀ n : ℕ, 2 ≤ n →
      Integrable (beErr α (F N) s Q n) (productLaw (F N) s n) ∧
      ∫ z, |beErr α (F N) s Q n z| ∂(productLaw (F N) s n) ≤ C' * W * (n : ℝ) ^ (-(1/8 : ℝ))

/-- L11: static estimate with the small score weights removed by truncation. -/
def ZspStaticTrunc (α T : ℝ) (F : ℕ → ℝ → Phase → ℝ) : Prop :=
  ∃ C' : ℝ, 0 ≤ C' ∧ ∀ N : ℕ, 2 ≤ N → ∀ s ∈ processTimeInterval T, ∀ Q : Phase → Phase → ℝ,
    ∀ W : ℝ, 0 ≤ W → (∀ z z', Q z z' = Q z' z) →
    ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) →
    (∀ z z', |Q z z'| ≤ W * F N s z ^ (-(1/512 : ℝ)) * F N s z' ^ (-(1/512 : ℝ)) ∧
      ‖beG Q z z'‖ ≤ W * F N s z ^ (-(1/512 : ℝ)) * F N s z' ^ (-(1/512 : ℝ))) →
    (∀ z, ∫ z', Q z z' ∂(vlasovMeasure (F N) s) = 0) →
      Integrable (beErr α (F N) s Q N) (productLaw (F N) s N) ∧
      ∫ z, |beErr α (F N) s Q N z| ∂(productLaw (F N) s N) ≤ C' * W * (N : ℝ) ^ (-(1/16 : ℝ))

/-- L13: the corrected likelihoods form a sweep. -/
def ZspSweepData (D : LinearisedData α T f) (P : ZsbArray D F χ) (R : ℝ) (hR : 0 < R)
    (N : ℕ) (hN : 1 ≤ N) (S : ℝ → Config N → Config N) (C : ConfigObservable N) : Prop :=
  ∃ A : VarSupSweep T N,
    (∀ (t : processTimeInterval T) s z, A.F t s z = zspF D P R hR N hN S C t s z) ∧
    (∀ (t : processTimeInterval T) s z, A.G t s z = zspError D P R hR N hN S C s t (S s z)) ∧
    ∀ z, IsCollisionFree z →
      (Continuous fun t : processTimeInterval T => A.F t t z - A.F t 0 z) ∧
      ∀ t : processTimeInterval T, A.F t t z - A.F t 0 z =
        pathLogRatio S (F N) (F N 0) t z
          - pairKernelAverage (fun x y => -(P R hR N hN).P 0 t x y) z
          - RieszChaos.m (A_t_R (P R hR N hN).UR t) + C 0 z - C t (S t z)

end RieszChaos.ProofsB
