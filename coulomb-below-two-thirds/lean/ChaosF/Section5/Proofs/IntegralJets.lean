module
public import ChaosF.Section5.Proofs.ParametricJets
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter
open scoped Topology

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Local integrable majorants, uniform in the time parameter, suffice
for jointly continuous parameterised integrals. -/
structure IntegralEnvelope (μ : Measure Ω) (F : ℝ → X → Ω → Y) : Prop where
  meas : ∀ t x, AEStronglyMeasurable (F t x) μ
  joint : ∀ᵐ a ∂μ, Continuous (fun p : ℝ×X=>F p.1 p.2 a)
  localBound : ∀ x₀, ∃ B : Ω→ℝ, Integrable B μ ∧
    ∀ᵐ a ∂μ, ∀ t x, ‖x-x₀‖ ≤ 1 → ‖F t x a‖ ≤ B a

lemma IntegralEnvelope.integrable {μ : Measure Ω} {F : ℝ → X → Ω → Y}
    (h : IntegralEnvelope μ F) (t : ℝ) (x : X) : Integrable (F t x) μ := by
  obtain ⟨B,hB,hb⟩ := h.localBound x
  exact hB.mono' (h.meas t x) (hb.mono fun a ha=>ha t x (by simp))

lemma IntegralEnvelope.continuous {μ : Measure Ω} {F : ℝ → X → Ω → Y}
    (h : IntegralEnvelope μ F) :
    Continuous (fun p : ℝ×X=>∫ a,F p.1 p.2 a ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨B,hB,hb⟩ := h.localBound p.2
  apply continuousAt_of_dominated (bound:=B)
  · exact Eventually.of_forall fun p=>h.meas p.1 p.2
  · have hn : ∀ᶠ q : ℝ×X in 𝓝 p, q.2 ∈ Metric.ball p.2 1 :=
      continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [hn] with q hq
    exact hb.mono fun a ha=>ha q.1 q.2 (by simpa [Metric.mem_ball,dist_eq_norm] using (Metric.mem_ball.mp hq).le)
  · exact hB
  · exact h.joint.mono fun a ha=>ha.continuousAt

/-- Exact derivative formula and the jointly continuous first spatial jet
under local domination. Time is not differentiated. -/
theorem integral_jet_step {μ : Measure Ω} {F : ℝ → X → Ω → Y}
    {D : ℝ → X → Ω → X →L[ℝ] Y}
    (hF : IntegralEnvelope μ F) (hD : IntegralEnvelope μ D)
    (hderiv : ∀ t, ∀ᵐ a ∂μ, ∀ x, HasFDerivAt (fun y=>F t y a) (D t x a) x) :
    let G := fun t x=>∫ a,F t x a ∂μ
    Jet1 G ∧ ∀ t x, fderiv ℝ (G t) x = ∫ a,D t x a ∂μ := by
  have hG (t : ℝ) (x₀ : X) : HasFDerivAt (fun x=>∫ a,F t x a ∂μ) (∫ a,D t x₀ a ∂μ) x₀ := by
    obtain ⟨B,hB,hb⟩ := hD.localBound x₀
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F:=F t) (F':=D t) (bound:=B) (s:=Metric.ball x₀ 1) (Metric.ball_mem_nhds _ one_pos)
      (Eventually.of_forall fun x=>hF.meas t x) (hF.integrable t x₀) (hD.meas t x₀) ?_ hB ?_
    · exact hb.mono fun a ha x hx=>ha t x (by simpa only [Metric.mem_ball,dist_eq_norm] using (Metric.mem_ball.mp hx).le)
    · exact (hderiv t).mono fun a ha x _=>ha x
  have he : ∀ t x,fderiv ℝ (fun y=>∫ a,F t y a ∂μ) x = ∫ a,D t x a ∂μ :=
    fun t x=>(hG t x).fderiv
  refine ⟨⟨hF.continuous,fun t x=>(hG t x).differentiableAt,?_⟩,he⟩
  simp_rw [he]
  exact hD.continuous

end
end ChaosF.Proofs
