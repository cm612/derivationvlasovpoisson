module

public import RieszChaos.ProofsB.Mid.MidN3Final
public import RieszChaos.ProofsB.Mid.MidEnlargeShell

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set MeasureTheory
open scoped ENNReal NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- N3 final common change of variables on the exact N2 impulse.
The smallness threshold is a fixed positive profile-dependent constant
on eq:mid0First, sufficient for every intermediate λ; spatial shell
variation has the matching c/2 bound. -/
theorem mid_N2_translation {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hdα : α≤2-d) (hd : 0≤d) (h : StrongProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ L₀ C K E : ℝ,0<L₀ ∧ 0≤C ∧ 0≤K ∧ 0<E ∧
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤L₀→L≤1→
      ∀ c B ν : ℝ,0<c→c≤B→2*B≤1→0<ν→ν≤1→∀ N : ℕ,0<N→
      (1+C+K*C)*((c^(-1+d)+L^3*c^(-2+d))/((N:ℝ)*ν))≤1/4→
      C*L/(N:ℝ)≤1/4→
      ∀ lam : ℝ,0≤lam→lam≤1→
      let δ : Phase×Phase→Pos := fun p=>(lam/(N:ℝ)) • n2A α f χ B c ν L s Φ p.1 p.2
      Measurable δ ∧ (∀ p,‖δ p‖≤1) ∧ (∀ p,K*L^3*‖δ p‖≤c/2) ∧
      (∀ H : Phase×Phase→ℝ≥0∞,Measurable H→
        ∫⁻ p,H ((p.1.1,p.1.2+δ p),(p.2.1,p.2.2+δ p)) ∂((vlasovMeasure f s).prod (vlasovMeasure f s))
        ≤ ENNReal.ofReal E*(∫⁻ p,H p ∂((vlasovMeasure f s).prod (vlasovMeasure f s)))) := by
  obtain ⟨L₀,C,hL₀,hC,HA⟩ := mid_N2_A_bounds hα hdα hd h hframe hχ
  obtain ⟨K,hK,HK⟩ := mid_enlarge_shell h.toBaseProfile hframe
  obtain ⟨E,hE,HE⟩ := mid_common_translation_product h
  refine ⟨L₀,C,K,E,hL₀,hC,hK,hE,?_⟩
  intro s hs L hL hLL hL1 c B ν hc hB h2B hν hν1 N hN hsmall hsmallL lam hlam hlam1 δ
  obtain ⟨hAm,hAb,hAlip⟩ := HA s hs L hL hLL hL1 c B ν hc hB h2B hν hν1
  have hAlip' (x x' w v v' : Pos) :
      ‖n2A α f χ B c ν L s Φ (x,v) (x',v+w)-n2A α f χ B c ν L s Φ (x,v') (x',v'+w)‖≤
      C*(L+L^3*c^(-2+d)/ν)*‖v-v'‖ := hAlip x x' v' v w
  have hsmall' := mid_translation_scale_small (N:=N) (d:=d) (K:=K) hN hc hν hL.le hL1 hC hK hsmall
    (Function.uncurry (n2A α f χ B c ν L s Φ)) hAm (fun p=>hAb _ _) hAlip' hsmallL lam hlam hlam1
  obtain ⟨hm,hlip,hb,hshell⟩ := hsmall'
  refine ⟨hm,hb,hshell,?_⟩
  exact HE s ⟨hs.1,by linarith [hs.2]⟩ δ hm hlip hb

end RieszChaos.ProofsB
