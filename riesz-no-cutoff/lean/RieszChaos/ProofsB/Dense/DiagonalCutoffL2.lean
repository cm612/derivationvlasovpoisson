module

public import RieszChaos.ProofsB.Dense.DiagonalRadialDefs
public import RieszChaos.ProofsB.Dense.DiagonalTimeIntegral

/-! # Squared (L^2) estimate for the actual regularised diagonal block -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- The score-difference aperture and the radial frame estimate suffice
for the actual regularised time integral on a retained group. The far
force and the centring field contribute only the bounded last term. -/
theorem dense_diagonal_cutoff_lintegral {χ : ℝ→ℝ} (hχ : SmoothCutoff χ)
    {K d t ξ B E D : ℝ} (hd : 0<d) (ht : 0≤t) (hξ : 0<ξ)
    (hB : 0≤B) (hE : 0≤E) (hD : 0≤D)
    (f : ℝ→Phase→ℝ) (Φ : ℝ→ℝ→Phase→Phase)
    (U : Set (Phase×Phase)) (hU : MeasurableSet U)
    [SFinite (vlasovMeasure f 0)]
    (hq : Measurable (fun z : ℝ×(Phase×Phase) =>
      denseRadial d (densePairFlow Φ z.1 0 z.2)))
    (hi : ∀ p∈U, IntegrableOn
      (fun s=>bKernel (regularisedPulledBackKernel 2 χ d f Φ) s p.1 p.2) (Ioc 0 t))
    (hψ : ∀ p∈U,∀ s∈Ioc 0 t,
      ‖velocityScore f s (Φ s 0 p.1)‖≤B ∧ ‖velocityScore f s (Φ s 0 p.2)‖≤B)
    (hfield : ∀ s∈Ioc 0 t,∀ x : Pos,‖regularisedRieszField 2 χ d f s x‖≤E)
    (hsmall : ∀ p∈U,∀ s∈Ioc 0 t,‖(Φ s 0 p.1).1-(Φ s 0 p.2).1‖≤ξ →
      ‖velocityScore f s (Φ s 0 p.1)-velocityScore f s (Φ s 0 p.2)‖≤D*ξ)
    (hrad :
      (∫⁻ p in U, ENNReal.ofReal (ξ^2) *
        (∫⁻ s in Ioc (0:ℝ) t,∫⁻ h in Ioc (0:ℝ) t,
          ENNReal.ofReal (denseRadial d (densePairFlow Φ s 0 p)*
            denseRadial d (densePairFlow Φ (s+h) 0 p)))
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))) ≤ ENNReal.ofReal K) :
    let C := 2*B*E+2*B*(ξ^2)⁻¹
    let μ := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
    (∫⁻ p in U, ENNReal.ofReal ((J_kernel (regularisedPulledBackKernel 2 χ d f Φ)
        t p.1 p.2)^2) ∂μ) ≤
      ENNReal.ofReal (64*D^2)*ENNReal.ofReal K+ENNReal.ofReal (2*C^2*t^2)*μ U := by
  let C := 2*B*E+2*B*(ξ^2)⁻¹
  have hC : 0≤C := by dsimp [C]; positivity
  let μ := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let τ := (volume : Measure ℝ).restrict (Ioc 0 t)
  let Q (s : ℝ) (p : Phase×Phase) := denseRadial d (densePairFlow Φ s 0 p)
  let R (p : Phase×Phase) := ENNReal.ofReal (ξ^2)*
    (∫⁻ s,∫⁻ h,ENNReal.ofReal (Q s p*Q (s+h) p) ∂τ ∂τ)
  have hRm : Measurable R := by
    let X := ((Phase×Phase)×ℝ)×ℝ
    have p₁ : Measurable (fun z : X=> (z.1.2,z.1.1)) := by fun_prop
    have p₂ : Measurable (fun z : X=> (z.1.2+z.2,z.1.1)) := by fun_prop
    have H₁ : Measurable (fun z : X=>Q z.1.2 z.1.1) := by
      change Measurable ((fun u : ℝ×(Phase×Phase)=>Q u.1 u.2) ∘ (fun z : X=>(z.1.2,z.1.1)))
      exact hq.comp p₁
    have H₂ : Measurable (fun z : X=>Q (z.1.2+z.2) z.1.1) := by
      change Measurable ((fun u : ℝ×(Phase×Phase)=>Q u.1 u.2) ∘ (fun z : X=>(z.1.2+z.2,z.1.1)))
      exact hq.comp p₂
    have H : Measurable (fun z : X=>ENNReal.ofReal (Q z.1.2 z.1.1*Q (z.1.2+z.2) z.1.1)) :=
      ENNReal.measurable_ofReal.comp (H₁.mul H₂)
    have Hh : Measurable (fun p : (Phase×Phase)×ℝ=>∫⁻ h,ENNReal.ofReal
        (Q p.2 p.1*Q (p.2+h) p.1) ∂τ) := H.lintegral_prod_right'
    have Hs : Measurable (fun p : Phase×Phase=>∫⁻ s,∫⁻ h,ENNReal.ofReal
        (Q s p*Q (s+h) p) ∂τ ∂τ) := Hh.lintegral_prod_right'
    exact measurable_const.mul Hs
  have hpoint (p : Phase×Phase) (hp : p∈U) :
      ENNReal.ofReal ((J_kernel (regularisedPulledBackKernel 2 χ d f Φ) t p.1 p.2)^2) ≤
        ENNReal.ofReal (64*D^2)*R p+ENNReal.ofReal (2*C^2*t^2) := by
    have hqm : Measurable (fun s=>Q s p) := by
      change Measurable ((fun z : ℝ×(Phase×Phase)=>Q z.1 z.2) ∘ (fun s : ℝ=>(s,p)))
      exact hq.comp (measurable_id.prodMk measurable_const)
    have hQ0 (s : ℝ) : 0≤Q s p := by unfold Q denseRadial; positivity
    have hqi : IntegrableOn (fun s=>Q s p) (Ioc 0 t) := by
      change Integrable (fun s=>Q s p) τ
      apply (integrable_const (d^2)⁻¹ (μ := τ)).mono' hqm.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun s=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (hQ0 s)]
        unfold Q denseRadial
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le (le_add_of_nonneg_right (norm_nonneg _)) 2)
    have H := dense_diagonal_time_integral ht hC hD hξ.le hqm hQ0 hqi (hi p hp)
      (fun s hs=>dense_diagonal_kernel_envelope hχ hd hξ hB hE hD f Φ s p.1 p.2
        (hψ p hp s hs).1 (hψ p hp s hs).2 (hfield s hs _) (hfield s hs _) (hsmall p hp s hs))
    unfold J_kernel
    rwa [ENNReal.ofReal_mul (by positivity : 0≤64*D^2),mul_assoc] at H
  change _ ≤ ENNReal.ofReal (64*D^2)*ENNReal.ofReal K+ENNReal.ofReal (2*C^2*t^2)*μ U
  calc
    _ ≤ ∫⁻ p in U,ENNReal.ofReal (64*D^2)*R p+ENNReal.ofReal (2*C^2*t^2) ∂μ :=
      lintegral_mono_ae ((ae_restrict_mem hU).mono hpoint)
    _ = ENNReal.ofReal (64*D^2)*(∫⁻ p in U,R p ∂μ)+ENNReal.ofReal (2*C^2*t^2)*μ U := by
      have hcR : Measurable (fun p => ENNReal.ofReal (64*D^2)*R p) := measurable_const.mul hRm
      rw [lintegral_add_left hcR,lintegral_const_mul _ hRm,lintegral_const,
        Measure.restrict_apply_univ]
    _ ≤ _ := add_le_add_left (mul_le_mul' le_rfl hrad) _

end RieszChaos.ProofsB
