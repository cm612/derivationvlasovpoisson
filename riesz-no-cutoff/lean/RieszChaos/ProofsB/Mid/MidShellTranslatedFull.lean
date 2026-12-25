module

public import RieszChaos.ProofsB.Mid.MidActualTranslatedFull
public import RieszChaos.ProofsB.Mid.MidImpulseSecondRow

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- Actual shifted full product, with N2 second row discharged. The
only open quantitative input is the M3 gradient second row G. The
offset can be the actual translated A/N or any measurable offset
independent of j. -/
theorem mid_shell_translated_full {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ : ℝ,0<h₀ ∧ ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ r h : ℝ,0 < r → r ≤ h → h ≤ h₀ →
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤u₀→∀ c B ν : ℝ,0<c→c≤B→4*B≤1→0<ν→
      ∀ w : ℝ→ℝ,Measurable w→(∀ u∈Icc 0 L,|w u|≤1)→
      ∀ δ : Phase→Phase→Pos,Measurable (Function.uncurry δ)→∀ G : ℝ,0≤G→
      let p := shlP T h α χ r f Φ s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
      let μ := vlasovMeasure f s
      (∀ i,∫ j,‖g i j‖^2 ∂μ≤G^2)→
      let V := midTranslatedDerivativeKernel g U δ
      Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) ∧
      (∀ i k : Phase,∫ j,V i j k ∂μ=0) ∧
      (∫ q : Phase×Phase×Phase,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ)))≤(C*G*Real.sqrt L*(shellJ B c : ℝ)*B^d)^2 := by
  obtain ⟨h₀,hh₀,H⟩ := mid_actual_translated_full_of_rows hα hα2 hd hdhalf hdα hbase hframe hχ
  obtain ⟨C,hC,u₀,hu₀,hu₀1,HR⟩ := mid_impulse_second_row hα hα2 hbase hframe
  refine ⟨h₀,hh₀,C,hC,u₀,hu₀,hu₀1,?_⟩
  intro r h hr hrh hhh s hs L hL hL0 c B ν hc hcB hB4 hν w hw hwb δ hδ G hG p g U μ hg V
  let R := C*Real.sqrt L*(shellJ B c : ℝ)*B^d
  have hR : 0≤R := by unfold R; positivity [hc.trans_le hcB]
  have hrow (i : Phase) : (∫ k,‖U i k‖^2 ∂μ)≤R^2 := (HR s hs L hL hL0 c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ w hw hwb i).2.2.1
  obtain ⟨hm,hj,hfull⟩ := H r h hr hrh hhh s hs L hL (hL0.trans hu₀1) c B ν hc hcB hν w hw hwb δ hδ G R hG hR hg hrow
  exact ⟨hm,hj,hfull.trans_eq (by unfold R; ring)⟩

end RieszChaos.ProofsB
