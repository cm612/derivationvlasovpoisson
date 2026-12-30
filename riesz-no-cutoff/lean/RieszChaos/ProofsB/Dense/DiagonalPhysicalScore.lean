module

public import RieszChaos.ProofsB.Dense.DiagonalPhysicalMeasure

/-! # The uncut diagonal geometry does not assume later physical densities -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 700000 in
/-- The exact regularised (J_t) kernel on a same-velocity group has the
sharp (t ξ^7log m) singular contribution and a bounded far-field
remainder. This combines the real two-time frame integral with the
symmetrised Coulomb score identity. -/
theorem dense_actual_regularised_diagonal_physical_measure {τ : ℝ} {f : ℝ→Phase→ℝ}
    {Φ : ℝ→ℝ→Phase→Phase}
    (hComp : ∀ t ∈ Icc 0 τ, ∀ s ∈ Icc 0 τ, ∀ z : Phase, Φ t s (Φ s 0 z) = Φ t 0 z)
    (hp : ∀ s ∈ Icc 0 τ, ∀ t ∈ Icc 0 τ, ∀ (y v w : Pos) (d : ℝ), 0 < d →
      (∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2 *
        (d+‖(Φ t s (y+z,v)).1-(Φ t s (y,w)).1‖)^2)⁻¹)) ≤
        ENNReal.ofReal (648*Real.pi/(d+|t-s| *‖v-w‖)))
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {m ξ t R F B E S : ℝ}
    (hm : 2  ≤  m) (hξ : 0<ξ) (hξ1 : ξ ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (htτ : 2*t ≤ τ) (hR : 0 ≤ R) (hF : 0 ≤ F)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hS : 0 ≤ S) (v₀ : Pos)
    (hPush : ∀ s ∈ Ioc 0 t, MeasurePreserving (Φ s 0) (vlasovMeasure f 0) (vlasovMeasure f s))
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
        t p.1 p.2)^2) ∂μ)  ≤ 
      ENNReal.ofReal (64*(5*S)^2*F^2*c*t*ξ^7*Real.log m) +
        ENNReal.ofReal (2*C^2*t^2)*μ U := by
  intro d μ hi hfield C c
  have hm0 : 0< m := by linarith
  have hd : 0< d := by dsimp [d]; positivity
  have hQ : Measurable (fun z : ℝ×(Phase×Phase)=>denseRadial d (densePairFlow Φ z.1 0 z.2)) := by
    have hm₁ : Measurable (fun z : ℝ×(Phase×Phase)=>((z.1,(0:ℝ)),z.2.1)) := by fun_prop
    have hm₂ : Measurable (fun z : ℝ×(Phase×Phase)=>((z.1,(0:ℝ)),z.2.2)) := by fun_prop
    exact (dense_radial_measurable d).comp ((hΦm.comp hm₁).prodMk (hΦm.comp hm₂))
  have hsmall (p : Phase×Phase) (hp : p∈U) (s : ℝ) (hs : s∈Ioc 0 t)
      (hnear : ‖(Φ s 0 p.1).1-(Φ s 0 p.2).1‖ ≤ ξ) :
      ‖velocityScore f s (Φ s 0 p.1)-velocityScore f s (Φ s 0 p.2)‖ ≤ (5*S)*ξ := by
    have hv := (hcell p hp s hs).2.2
    have hv' := mem_ball.mp hv
    rw [dist_zero_right] at hv'
    change ‖(Φ s 0 p.2).2-(Φ s 0 p.1).2‖<4*ξ at hv' 
    exact dense_same_group_score_gap_at hS hξ.le (hscore s hs _ _) hnear (by rw [norm_sub_rev]; exact hv'.le)
  have hR' := dense_diagonal_radial_physical_measure hComp hp hm hξ hξ1 ht ht1 htτ hR hF v₀ hPush
    hSf hfm hΦm U hU hcell hbound
  have hR'' : _  ≤  ENNReal.ofReal (F^2*(c*t*ξ^7*Real.log m)) := hR'.trans_eq (by
    rw [ENNReal.ofReal_mul (sq_nonneg F)])
  have Hfin := dense_diagonal_cutoff_lintegral hχ hd ht hξ hB hE (by positivity : 0 ≤ 5*S)
    f Φ U hU hQ hi (fun p _ s hs=>⟨hψ s hs _,hψ s hs _⟩) hfield hsmall hR''
  refine Hfin.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 64*(5*S)^2)]
  congr 2
  change 64*(5*S)^2*(F^2*(c*t*ξ^7*Real.log m))=64*(5*S)^2*F^2*c*t*ξ^7*Real.log m
  ring

end RieszChaos.ProofsB
