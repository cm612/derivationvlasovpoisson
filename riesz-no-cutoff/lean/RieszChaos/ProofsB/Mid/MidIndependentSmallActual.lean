module
public import RieszChaos.ProofsB.Mid.MidIndependentCenteredSmallSum
public import RieszChaos.ProofsB.Mid.MidMutualSmallRows
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
/-- The actual independent residual inner and slow centered pieces.
Each has its physical small row, including the exact cubic velocity
factor; their combined absolute first cost is mid1First. -/
theorem mid_independent_small_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hd : 0 ≤ d) (hdα : d ≤ 2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C₁ C₂ : ℝ,0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ s∈profileTimeInterval T,∀ c B ν : ℝ,0<c→c ≤ B→B ≤ 1→0<ν→∀ N : ℕ,0<N→
    let μ := vlasovMeasure f s
    let U₁ (i k : Phase) := χ (‖i.1-k.1‖/c)•rieszKernel α (i.1-k.1)
    let U₂ (i k : Phase) := χ (‖i.2-k.2‖/ν)•midAnnulusSpace α χ c B (i.1-k.1)
    ∀ g : Phase→Phase→(Pos→L[ℝ]ℝ),Measurable (Function.uncurry g)→∀ D : ℝ≥0∞,
    (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ ≤ D)→
    let Bnd (U : Phase→Phase→Pos) := ∫⁻ X : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
       g (X i) (X j) (U (X i) (X k)-∫ y,U (X i) y ∂μ))| ∂(Measure.pi fun _ : Fin N=>μ)
    Bnd U₁ ≤ 2*(N:ℝ≥0∞)*D*ENNReal.ofReal (C₁*c^(1+d)) ∧
    Bnd U₂ ≤ 2*(N:ℝ≥0∞)*D*ENNReal.ofReal (C₂*(shellJ B (c/2):ℝ)*ν^3*B^(1+d)) := by
  obtain ⟨C₁,C₂,hC₁,hC₂,H⟩ := mid_mutual_small_rows hα hα2 hd hdα hb hframe hχ
  refine ⟨C₁,C₂,hC₁,hC₂,?_⟩
  intro s hs c B ν hc hcB hB1 hν N hN μ U₁ U₂ g hgm D hD Bnd
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs
  have hB : 0<B := hc.trans_le hcB
  have hχm (a : ℝ) (ha : 0<a) : Measurable (fun w : Pos=>χ (‖w‖/a)) := by
    have hcont : Continuous (fun w : Pos=>‖w‖/a) := continuous_norm.div_const _
    exact (hχ.contDiffOn.continuousOn.comp_continuous hcont (fun w=>by change 0 ≤ ‖w‖/a; positivity)).measurable
  have hU1 : Measurable (Function.uncurry U₁) :=
    ((hχm c hc).comp (measurable_fst.fst.sub measurable_snd.fst)).smul
      ((pr_rieszKernel_measurable α).comp (measurable_fst.fst.sub measurable_snd.fst))
  have hU2 : Measurable (Function.uncurry U₂) :=
    ((hχm ν hν).comp (measurable_fst.snd.sub measurable_snd.snd)).smul
      (((rk_regKernel_contDiff hα.1 hχ hc).continuous.sub (rk_regKernel_contDiff hα.1 hχ hB).continuous).measurable.comp
        (measurable_fst.fst.sub measurable_snd.fst))
  exact ⟨mid_independent_centered_small_sum hN g U₁ hgm hU1 D _ ENNReal.ofReal_ne_top hD (fun i=>(H s hs c B ν hc hcB hB1 hν i).1),
    mid_independent_centered_small_sum hN g U₂ hgm hU2 D _ ENNReal.ofReal_ne_top hD (fun i=>(H s hs c B ν hc hcB hB1 hν i).2)⟩
end RieszChaos.ProofsB
