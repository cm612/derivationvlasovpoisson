module

public import RieszChaos.ProofsB.Dense.DiagonalActualBound
public import RieszChaos.ProofsB.SoftVlasovFrameCore

/-! # The physical short-time diagonal estimate with no extension of the solution -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory
open scoped ENNReal

/-- Use the physical short-time Vlasov frame, without requiring
classical solvability for even one extra unit of time. -/
theorem dense_short_regularised_diagonal {T L : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase} (hT : 0<T) (H : SoftVlasovFrameFields T f Φ) (hL : 0 ≤ L)
    (hlip : ∀ s∈softTimeInterval T,∀ z z' : Phase,
      ‖rieszField 2 f s z.1-rieszField 2 f s z'.1‖ ≤ L*phaseDist z z')
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {m ξ t R F B E S : ℝ}
    (hm : 2 ≤ m) (hξ : 0<ξ) (hξ1 : ξ ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (htτ : 2*t ≤ denseFrameHorizon T L) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hS : 0 ≤ S) (v₀ : Pos)
    [SFinite (vlasovMeasure f 0)]
    (hSf : ∀ s∈Ioc 0 t, SFinite (vlasovMeasure f s))
    (hfm : ∀ s∈Ioc 0 t, Measurable (f s))
    (hΦm : Measurable (fun z : (ℝ×ℝ)×Phase => Φ z.1.1 z.1.2 z.2))
    (U : Set (Phase×Phase)) (hU : MeasurableSet U)
    (hcell : ∀ p∈U,∀ s∈Ioc 0 t, let q := densePairFlow Φ s 0 p
      q.1.1∈closedBall (0:Pos) R ∧ q.1.2∈closedBall v₀ (2*ξ) ∧
        q.2.2-q.1.2∈ball (0:Pos) (4*ξ))
    (hbound : ∀ s∈Ioc 0 t,∀ z : Phase,f s z ≤ F)
    (hψ : ∀ s∈Ioc 0 t,∀ z : Phase,‖velocityScore f s z‖ ≤ B)
    (hscore : ∀ s∈Ioc 0 t,∀ z z' : Phase,
      ‖velocityScore f s z-velocityScore f s z'‖ ≤ S*phaseDist z z') :
    let d := (m^4)⁻¹
    let μ := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
    (∀ p∈U, IntegrableOn
      (fun s=>bKernel (regularisedPulledBackKernel 2 χ d f Φ) s p.1 p.2) (Ioc 0 t)) →
    (∀ s∈Ioc 0 t,∀ x : Pos,‖regularisedRieszField 2 χ d f s x‖ ≤ E) →
    let C := 2*B*E+2*B*(ξ^2)⁻¹
    let c := (8*648*224)*Real.pi^2*tbW^2*R^3
    (∫⁻ p in U, ENNReal.ofReal ((J_kernel (regularisedPulledBackKernel 2 χ d f Φ)
        t p.1 p.2)^2) ∂μ) ≤
      ENNReal.ofReal (64*(5*S)^2*F^2*c*t*ξ^7*Real.log m) +
        ENNReal.ofReal (2*C^2*t^2)*μ U := by
  obtain ⟨hτ,hτT,hτ1,hrel⟩ :=
    dense_frame_relative_position_error_on (α:=2) hT H.identity H.deriv L hL hlip
  have hsub : Icc (0:ℝ) (denseFrameHorizon T L) ⊆ softTimeInterval T := Icc_subset_Icc_right hτT
  have h0 : (0:ℝ)∈softTimeInterval T := ⟨le_rfl,hT.le⟩
  exact dense_actual_regularised_diagonal_on
    (fun t ht s hs z=>H.composition t (hsub ht) s (hsub hs) 0 h0 z)
    (fun s hs=>H.pushes_measure s (hsub hs))
    (dense_frame_convolution_of_error hτ1 hrel)
    hχ hm hξ hξ1 ht ht1 htτ hR hF hB hE hS v₀ hSf hfm hΦm U hU hcell hbound hψ hscore

end RieszChaos.ProofsB
