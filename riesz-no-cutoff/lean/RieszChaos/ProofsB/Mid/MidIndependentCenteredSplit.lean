module
public import RieszChaos.ProofsB.Mid.MidMutualPiecesIntegrable
public import RieszChaos.ProofsB.Mid.MidMutualSmallRows
public import RieszChaos.ProofsB.Mid.MidN2Adapter
public import RieszChaos.ProofsB.IndDSplit
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
/-- Exact independent residual force split after centering each of
the three genuinely omitted kernels against the original law.
Both transition regions are retained in the identity. -/
theorem mid_independent_centered_split {α T c B ν : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hB1 : B≤1) (hν : 0<ν)
    {s : ℝ} (hs : s∈profileTimeInterval T) :
    let μ := vlasovMeasure f s
    let A (i k : Phase) := midAnnulusRaw α χ c B ν i k
    let U₀ (i k : Phase) := regularisedKernel α χ B (i.1-k.1)
    let U₁ (i k : Phase) := χ (‖i.1-k.1‖/c)•rieszKernel α (i.1-k.1)
    let U₂ (i k : Phase) := χ (‖i.2-k.2‖/ν)•midAnnulusSpace α χ c B (i.1-k.1)
    let ctr (U : Phase→Phase→Pos) (i k : Phase) := U i k-∫ y,U i y ∂μ
    ∀ i k, rieszKernel α (position i-position k)-rieszField α f s (position i)-centredKernel α f χ B c ν Φ s s i k
      =ctr U₀ i k+ctr U₁ i k+ctr U₂ i k := by
  intro μ A U₀ U₁ U₂ ctr i k
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs
  have hB : 0<B := hc.trans_le hcB
  have he (k : Phase) : rieszKernel α (position i-position k)= A i k+U₀ i k+U₁ i k+U₂ i k :=
    mid_mutual_soft_split (α:=α) (χ:=χ) hc hcB i k
  obtain ⟨hAint,hU0I,hU1I,hU2I⟩ := mid_mutual_pieces_integrable hα hα2 hb hframe hχ hc hcB hB1 hν hs i
  have hK : rieszField α f s (position i)=∫ k,rieszKernel α (position i-position k) ∂μ := indd_marginal hα hb hframe hs _
  simp_rw [he] at hK
  have hAi : Integrable (A i) μ := hAint
  have h0i : Integrable (U₀ i) μ := hU0I
  have h1i : Integrable (U₁ i) μ := hU1I
  have h2i : Integrable (U₂ i) μ := hU2I
  have h01 : Integrable (fun k=>A i k+U₀ i k) μ := hAi.add h0i
  have h012 : Integrable (fun k=>A i k+U₀ i k+U₁ i k) μ := h01.add h1i
  rw [integral_add h012 h2i,integral_add h01 h1i,integral_add hAi h0i] at hK
  have hR : centredKernel α f χ B c ν Φ s s i k=A i k-∫ y,A i y ∂μ := by
    unfold centredKernel centring
    have hr (y : Phase) : rawKernel α χ B c ν Φ s s i y=A i y := by rw [mid_N2_raw_eq,hframe.characteristics.identity s hs,hframe.characteristics.identity s hs]
    simp_rw [hr]
    rfl
  rw [he,hK,hR]
  unfold ctr
  abel
end RieszChaos.ProofsB
