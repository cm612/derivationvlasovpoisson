module

public import RieszChaos.ProofsB.Mid.MidCenteredMajorantRows
public import RieszChaos.ProofsB.Mid.MidShiftedImpulseDomination
public import RieszChaos.ProofsB.Mid.MidImpulseJointMeas

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/- Actual weighted impulse first row for any bounded measurable
clock and both orientations. This is the physical L B^(1+d) row up to
the dyadic count, deduced from the enlarged majorant at zero shift. -/
theorem mid_impulse_first_row {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∃ u₀ : ℝ,0<u₀ ∧ u₀≤1 ∧
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤u₀→∀ c B ν d : ℝ,0<c→c≤B→4*B≤1→0<ν→0≤d→d<1/2→d≤2-α→
      ∀ χ,SmoothCutoff χ→∀ w : ℝ→ℝ,Measurable w→(∀ u∈Icc 0 L,|w u|≤1)→∀ p : Phase,
      let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
      let μ := vlasovMeasure f s
      Integrable (fun z=>‖U p z‖) μ ∧ Integrable (fun z=>‖U z p‖) μ ∧
      (∫ z,‖U p z‖ ∂μ)≤C*L*(shellJ B c : ℝ)*B^(1+d) ∧
      (∫ z,‖U z p‖ ∂μ)≤C*L*(shellJ B c : ℝ)*B^(1+d) := by
  obtain ⟨K,C₀,hK,hC₀,H⟩ := mid_shifted_impulse_domination hα hα2 hbase hframe
  obtain ⟨C,hC,u₀,hu₀,hu₀1,HC⟩ := mid_centered_majorant_rows hα hα2 hbase hframe hC₀
  refine ⟨C,hC,u₀,hu₀,hu₀1,?_⟩
  intro s hs L hL hL0 c B ν d hc hcB hB4 hν hd hdhalf hdα χ hχ w hw hwb p U μ
  have hL1 : L≤1 := hL0.trans hu₀1
  have hB : 0<B := hc.trans_le hcB
  let M := midCenteredMajorant α Φ s L B c d C₀
  obtain ⟨hMm,hMsym,hM1,_,_⟩ := HC s hs L hL hL0 B c d hc hcB hB4 hd hdhalf (by linarith)
  have hdom (i k : Phase) : ‖U i k‖≤M i k := by
    have HH := H s hs L hL hL1 i.1 k.1 i.2 k.2 0 c B ν d hc hcB hν hB4 hd hdhalf (by linarith) χ hχ (by simp; positivity) w hwb
    change ‖U i k‖≤_
    simpa [M,midCenteredMajorant] using HH
  obtain ⟨hUm,_⟩ := mid_impulse_joint_measurable hα.1 hbase hframe hχ hs hL hL1 hc hcB hν w hw hwb
  change Measurable (Function.uncurry U) at hUm
  have hrow (Q : Phase→Pos) (hQm : Measurable Q) (hQ : ∀ z,‖Q z‖≤M p z) :
      Integrable (fun z=>‖Q z‖) μ ∧
      (∫ z,‖Q z‖ ∂μ)≤C*L*(shellJ B c:ℝ)*B^(1+d) := by
    have hI : Integrable (fun z=>‖Q z‖) μ := (hM1 p).1.mono' hQm.norm.aestronglyMeasurable
      (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact hQ z)
    exact ⟨hI,(integral_mono hI (hM1 p).1 hQ).trans (hM1 p).2⟩
  have hmap1 : Measurable (fun z : Phase=>(p,z)) := measurable_const.prodMk measurable_id
  have hmap2 : Measurable (fun z : Phase=>(z,p)) := measurable_id.prodMk measurable_const
  have hmu1 : Measurable (U p) := by
    have Hm : Measurable ((Function.uncurry U) ∘ (fun z : Phase=>(p,z))) := hUm.comp hmap1
    exact Hm
  have hmu2 : Measurable (fun z=>U z p) := by
    have Hm : Measurable ((Function.uncurry U) ∘ (fun z : Phase=>(z,p))) := hUm.comp hmap2
    exact Hm
  obtain ⟨hI,hR⟩ := hrow (U p) hmu1 (hdom p)
  obtain ⟨hI',hR'⟩ := hrow (fun z=>U z p) hmu2
    (fun z=>(hdom z p).trans_eq (hMsym z p).1)
  exact ⟨hI,hI',hR,hR'⟩

end RieszChaos.ProofsB
