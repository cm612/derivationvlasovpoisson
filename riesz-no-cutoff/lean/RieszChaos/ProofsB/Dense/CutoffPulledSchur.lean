module

public import RieszChaos.ProofsB.Dense.CutoffSchur

/-! # Pullback of the omitted-core Schur bound -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

/-- A measure-preserving change of one-particle coordinates preserves
both Schur row budgets, including for a nonsymmetric kernel. -/
theorem dense_pullback_schur {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} {e : E→F} (he : MeasurePreserving e μ ν)
    (K : F→F→ℝ) (hK : Measurable (Function.uncurry K)) {M : ℝ≥0∞}
    (hrow : ∀ x,(∫⁻ y,ENNReal.ofReal |K x y| ∂ν)≤M)
    (hcol : ∀ y,(∫⁻ x,ENNReal.ofReal |K x y| ∂ν)≤M) :
    Measurable (fun p : E×E=>K (e p.1) (e p.2)) ∧
    (∀ x,(∫⁻ y,ENNReal.ofReal |K (e x) (e y)| ∂μ)≤M) ∧
    (∀ y,(∫⁻ x,ENNReal.ofReal |K (e x) (e y)| ∂μ)≤M) := by
  have hm : Measurable (fun p : E×E=>K (e p.1) (e p.2)) :=
    hK.comp ((he.measurable.comp measurable_fst).prodMk (he.measurable.comp measurable_snd))
  refine ⟨hm,?_,?_⟩
  · intro x
    have hM : Measurable (fun y=>ENNReal.ofReal |K (e x) y|) :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp (hK.comp (measurable_const.prodMk measurable_id)))
    exact (he.lintegral_comp hM).le.trans (hrow (e x))
  · intro y
    have hM : Measurable (fun x=>ENNReal.ofReal |K x (e y)|) :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp (hK.comp (measurable_id.prodMk measurable_const)))
    exact (he.lintegral_comp hM).le.trans (hcol (e y))

set_option maxHeartbeats 650000 in
/-- Pulling back along the actual Vlasov pushforward preserves the Schur
bounds for the omitted core at each fixed time. -/
theorem dense_cutoff_pulled_schur {T : ℝ} {f : ℝ→Phase→ℝ} (hf : SoftProfileCoulomb T f)
    {Φ : ℝ→ℝ→Phase→Phase} (H : IsSoftVlasovFrameOn T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s d F B : ℝ} (hs : s∈softTimeInterval T)
    (hd : 0<d) (hF : 0≤F) (hB : 0≤B)
    (hρ : ∀ x, |spatialDensity f s x|≤F) (hψ : ∀ p,‖velocityScore f s p‖≤B)
    [IsProbabilityMeasure (vlasovMeasure f s)] :
    let A (p q : Phase) := pulledBackKernel 2 f Φ s p q-regularisedPulledBackKernel 2 χ d f Φ s p q
    let M := ENNReal.ofReal (2*B*F*tailBallR d)
    Measurable (Function.uncurry A) ∧
    (∀ p,∫⁻ q,ENNReal.ofReal |A p q| ∂(vlasovMeasure f 0) ≤ M) ∧
      (∀ q,∫⁻ p,ENNReal.ofReal |A p q| ∂(vlasovMeasure f 0) ≤ M) := by
  let K (p q : Phase) := linearisedKernel 2 f s p q-regularisedLinearisedKernel 2 χ d f s p q
  have hK : Measurable (Function.uncurry K) :=
    (measurable_linearisedKernel_soft hf hs).sub (measurable_regularisedLinearisedKernel_soft hχ hf hs hd.le)
  let M := ENNReal.ofReal (2*B*F*tailBallR d)
  have hsch : (∀ p : Phase, (∫⁻ q,ENNReal.ofReal |K p q| ∂(vlasovMeasure f s)) ≤ M) ∧
      (∀ q : Phase, (∫⁻ p,ENNReal.ofReal |K p q| ∂(vlasovMeasure f s)) ≤ M) :=
    dense_cutoff_physical_schur hf hχ hs hd hF hB hρ hψ
  exact dense_pullback_schur (H.pushes_measure s hs) K hK hsch.1 hsch.2

end RieszChaos.ProofsB
