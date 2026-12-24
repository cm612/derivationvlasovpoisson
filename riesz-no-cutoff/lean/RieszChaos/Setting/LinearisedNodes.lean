module

public import RieszChaos.Proofs.Centring
public import RieszChaos.Setting.Linearised
public import RieszChaos.Proofs.KernelAdjoint
public import RieszChaos.Proofs.Propagator
public import RieszChaos.Proofs.PulledBackContinuity2
public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.Proofs.VlasovFrame

/-!
# The linearised equation: kernels, operators, propagator (statements)

Frozen statements, moved verbatim from `Infra/Schatten.lean` and
`Setting/Linearised.lean` (2026-12-24), so that the proofs in
`RieszChaos/Proofs/` can import the definitions. Proof files never import
this file.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProduct InnerProductSpace NNReal ENNReal

namespace RieszChaos

section KernelLayer

variable {X : Type*} [MeasurableSpace X]

/-- **Proved (kernel–operator Hilbert–Schmidt bridge).** If `K` is a
Hilbert–Schmidt kernel on `μ.prod μ` and `T` is a bounded operator on `L²(μ)`
represented by `K`, then `T` is Hilbert–Schmidt. (TeX 176–180, 485–493; -/
theorem isHilbertSchmidt_of_representsIntegralOperator {μ : Measure X} [SFinite μ]
    {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    IsHilbertSchmidt T :=
  Proofs.isHilbertSchmidt_of_representsIntegralOperator_proof hK hT

/-- **Proved (symmetric kernel to self-adjoint operator bridge).** If `K` is
a symmetric Hilbert–Schmidt kernel on `μ.prod μ` and `T` is a bounded operator
on `L²(μ)` represented by `K`, then `T` is self-adjoint. (TeX 176–188; -/
theorem isSelfAdjoint_of_representsIntegralOperator {μ : Measure X} [SFinite μ]
    {K : X → X → ℝ} (hK : IsHilbertSchmidtKernel μ K) (hKsym : IsSymmetricKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    IsSelfAdjoint T :=
  Proofs.isSelfAdjoint_of_representsIntegralOperator_proof hK hKsym hT

end KernelLayer

/-- **Proved (adjoint kernel representation through Schur bounds,
frozen statement).** If `K` satisfies the two Schur bounds and `T` is represented by
`K`, then `T†` is represented by the transposed kernel (TeX 176–188,
376–382). -/
theorem representsIntegralOperator_adjoint {μ : Measure Phase} [SFinite μ]
    {K : Phase → Phase → ℝ} (hK : IsSchurKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (transposedKernel K) (T†) :=
  Proofs.representsIntegralOperator_adjoint_proof hK hT

/-- **Proved (adjoint kernel representation, Hilbert–Schmidt form,
frozen statement).** If `K` is a Hilbert–Schmidt kernel on `μ × μ` and `T` is a
bounded operator on `L²(μ)` represented by `K`, then the `L²(μ)`-adjoint
`T†` is represented by the transposed kernel `K^*(z,z') = K(z',z)`
(TeX 176–188, 376–382). -/
theorem representsIntegralOperator_adjoint_of_hilbertSchmidt {μ : Measure Phase} [SFinite μ]
    {K : Phase → Phase → ℝ} (hK : IsHilbertSchmidtKernel μ K)
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hT : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (transposedKernel K) (T†) :=
  Proofs.representsIntegralOperator_adjoint_of_hilbertSchmidt_proof hK hT

/-- **Open proof node (physical centring, Phase 3).** Under `eq:base`, the
physical linearised kernel `T_t` is separately centred with respect to
`f_t dz` (TeX 176–180, 380–382): the mean in `z'` vanishes by the
definition `E_t = K * ρ_t` of `rieszField`, and the mean in `z` vanishes
by integration in velocity using `ψ_t = ∇_v log f_t`. -/
theorem linearisedKernel_separatelyCentred {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) (hα : IsRieszExponent α) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f t) (linearisedKernel α f t) :=
  Proofs.linearisedKernel_separatelyCentred_proof h hα ht

/-- **Open proof node (regularised physical centring, Phase 3).** Under
`eq:base`, the regularised kernel `T_t^R` is separately centred with
respect to `f_t dz`, now using its own centring field
`E_t^R = K^R * ρ_t` and integration in velocity (TeX 389–393). -/
theorem regularisedLinearisedKernel_separatelyCentred {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f t)
      (regularisedLinearisedKernel α χ R f t) :=
  Proofs.regularisedLinearisedKernel_separatelyCentred_proof h hα hχ hR ht

/-- **Open proof node (fixed-frame centring, Phase 3).** In the fixed
initial Vlasov frame, the pulled-back kernel is separately centred with
respect to `f_0 dz`, by `IsVlasovFrame.pushes_measure` and the physical
centring (TeX 168–180, 380–382). -/
theorem pulledBackKernel_separatelyCentred {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (hcentred : ∀ t ∈ profileTimeInterval T,
      IsSeparatelyCentredKernel (vlasovMeasure f t) (linearisedKernel α f t))
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t) :=
  Proofs.pulledBackKernel_separatelyCentred_proof hframe hcentred ht

/-- **(Vlasov characteristic frame).** Under
`eq:base`, the characteristic ODE of `eq:vlasov` has a two-time flow
`Φ_{t,s}` on `[0,T+1]`, and the forward map `Φ_{t,0}` pushes `f_0 dz` to
`f_t dz` (TeX 88–92, 168–178). -/
theorem exists_vlasovFrame {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) (hα : IsRieszExponent α) :
    ∃ Φ : ℝ → ℝ → Phase → Phase, IsVlasovFrame α T f Φ :=
  Proofs.exists_vlasovFrame_proof h hα

/-- **(Schur boundedness of the pulled-back operator,
Phase 3).** Under `eq:base` with `1 < α < 3`, on `t ∈ [0,T+1]` the
pulled-back kernel defines a bounded integral operator `T_t` on
`L²(f_0 dz)` by Schur's test (TeX 176–181). -/
theorem exists_pulledBackOperator {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) :
    ∃ Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      RepresentsPulledBackKernelsOn α f Φ (profileTimeInterval T) Tfam :=
  Proofs.exists_pulledBackOperator_proof hbase hα hframe

/-- **Open proof node (norm continuity of the pulled-back generator, Phase 3).**
Under `eq:base`, the pulled-back integral operator `T_t` is norm-continuous
on `[0,T+1]` (TeX 176–181 and the review's Schur/dominated-convergence
argument). -/
theorem continuousOn_pulledBackOperator {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hrep : RepresentsPulledBackKernelsOn α f Φ (profileTimeInterval T) Tfam) :
    ContinuousOn Tfam (profileTimeInterval T) :=
  Proofs.continuousOn_pulledBackOperator_proof hbase hα hframe Tfam hrep

/-- **(Bounded regularised operator, Phase 3).** For
`χ` a smooth cutoff, `R > 0` and `t ∈ [0,T+1]`, the regularised
pulled-back kernel defines a bounded integral operator on `L²(f_0 dz)`
(TeX 389–393). -/
theorem exists_regularisedPulledBackOperator {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) :
    ∃ Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      RepresentsRegularisedPulledBackKernelsOn α χ R f Φ (profileTimeInterval T) Tfam :=
  Proofs.exists_regularisedPulledBackOperator_proof hbase hα hχ hR hframe

/-- **Proved (propagator existence on an interval, frozen statement).** If
`T_s` is norm-continuous on `S = [a,b]` and represented by kernels `K_s`,
then the forward integral equation has a bounded two-parameter propagator on
`L²(μ)` for all `s,t ∈ S` (TeX 172–175, 484–494). -/
theorem exists_isLinearisedPropagator {μ : Measure Phase} {a b : ℝ}
    {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hrep : ∀ t ∈ Set.Icc a b, RepresentsIntegralOperator (K t) (T t))
    (hcont : ContinuousOn T (Set.Icc a b)) :
    ∃ U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
      IsLinearisedPropagator (Set.Icc a b) K T U :=
  Proofs.exists_isLinearisedPropagator_proof hrep hcont

/-- **Open existence node (propagator-only linearised data).** Under
`eq:base` and `1 < α < 3`, the Vlasov frame, pulled-back generator and
bounded propagator exist, with fixed-frame separate centring and finite
Schur bounds. No spectral resolution or Hilbert–Schmidt assertion is included
(TeX 88–92, 106–114, 168–180, 380–382, 475–482). -/
theorem exists_linearisedPropagatorData {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f) :
    Nonempty (LinearisedPropagatorData α T f) :=
  Proofs.exists_linearisedPropagatorData_proof hα hbase

end RieszChaos
