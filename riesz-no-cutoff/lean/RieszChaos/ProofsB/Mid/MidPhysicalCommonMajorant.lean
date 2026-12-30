module

public import RieszChaos.ProofsB.Mid.MidN3Translation
public import RieszChaos.ProofsB.Mid.MidCenteredMajorantRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- N3 physical common shift and physical absolute impulse majorant
with the same constants, simultaneously for every chord parameter
and every bounded clock. This synchronizes the shell-enlargement
constant with the translation smallness condition. -/
theorem mid_physical_common_majorant {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (h : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C K E C₀ C₂ : ℝ,0<L₀ ∧ L₀≤1 ∧ 0≤C ∧ 0≤K ∧ 0<E ∧ 0≤C₀ ∧ 0≤C₂ ∧
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→
      ∀ c B ν : ℝ,0<c→c≤B→4*B≤1→0<ν→ν≤1→∀ N : ℕ,0<N→
      (1+C+K*C)*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4→
      C*L/(N:ℝ)≤1/4→
      let A := n2A α f χ B c ν L s Φ
      let M := midCenteredMajorant α Φ s L B c d C₀
      let μ := vlasovMeasure f s
      Measurable (Function.uncurry M) ∧ (∀ i k,0≤M i k) ∧
      (∀ i,Integrable (fun k=>M i k^2) μ ∧ ∫ k,M i k^2 ∂μ≤C₂*L*(shellJ B c:ℝ)^2*B^(2*d)) ∧
      ∀ lam : ℝ,0≤lam→lam≤1→
      let δ : Phase×Phase→Pos := fun q=>(lam/(N:ℝ)) • A q.1 q.2
      let Tshift (q : Phase×Phase) := ((q.1.1,q.1.2+δ q),(q.2.1,q.2.2+δ q))
      Measurable δ ∧
      (∀ H : Phase×Phase→ℝ≥0∞,Measurable H→(∫⁻ q,H (Tshift q) ∂(μ.prod μ))≤ENNReal.ofReal E*(∫⁻ q,H q ∂(μ.prod μ))) ∧
      (∀ w : ℝ→ℝ,(∀ u∈Icc 0 L,|w u|≤1)→∀ q : Phase×Phase,
        ‖∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s q.1 q.2‖≤M (Tshift q).1 (Tshift q).2) := by
  obtain ⟨L₁,C,hL₁,hC,HA⟩ := mid_N2_A_bounds hα.1 (by linarith) hd h hframe hχ
  obtain ⟨K,C₀,hK,hC₀,HM⟩ := mid_shifted_impulse_domination hα hα2 h.toBaseProfile hframe
  obtain ⟨C₂,hC₂,L₂,hL₂,hL₂1,HR⟩ := mid_centered_majorant_rows hα hα2 h.toBaseProfile hframe hC₀
  obtain ⟨E,hE,HE⟩ := mid_common_translation_product h
  refine ⟨min L₁ L₂,C,K,E,C₀,C₂,lt_min hL₁ hL₂,(min_le_right _ _).trans hL₂1,hC,hK,hE,hC₀,hC₂,?_⟩
  intro s hs L hL hL0 c B ν hc hcB hB4 hν hν1 N hN hsmall hsmallL A M μ
  have hL1 : L≤1 := hL0.trans ((min_le_right _ _).trans hL₂1)
  have hB2 : 2*B≤1 := by linarith [hc.trans_le hcB]
  obtain ⟨hAm,hAb,hAlip⟩ := HA s hs L hL (hL0.trans (min_le_left _ _)) hL1 c B ν hc hcB hB2 hν hν1
  obtain ⟨hMm,hM0,_,hM2,_⟩ := HR s hs L hL (hL0.trans (min_le_right _ _)) B c d hc hcB hB4 hd hdhalf (by linarith)
  refine ⟨hMm,fun i k=>(hM0 i k).2,hM2,?_⟩
  intro lam hlam hlam1 δ Tshift
  have hAlip' (x x' w v v' : Pos) :
    ‖A (x,v) (x',v+w)-A (x,v') (x',v'+w)‖≤C*(L+L^3*c^(-2+d)/ν)*‖v-v'‖ := hAlip x x' v' v w
  obtain ⟨hδ,hlip,hb,hshell⟩ := mid_translation_scale_small hN hc hν hL.le hL1 hC hK hsmall
    (Function.uncurry A) hAm (fun p=>hAb _ _) hAlip' hsmallL lam hlam hlam1
  refine ⟨hδ,HE s ⟨hs.1,by linarith [hs.2]⟩ δ hδ hlip hb,?_⟩
  intro w hw q
  exact HM s hs L hL hL1 q.1.1 q.2.1 q.1.2 q.2.2 (δ q) c B ν d hc hcB hν hB4 hd hdhalf (by linarith) χ hχ (hshell q) w hw

end RieszChaos.ProofsB
