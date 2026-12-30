module

public import RieszChaos.ProofsB.Mid.MidTranslatedDerivativeFull
public import RieszChaos.ProofsB.Mid.MidShellProjectionCenter
public import RieszChaos.ProofsB.N2.N2MainL2

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Actual translated primitive derivative full product with A/LU
clock. The sole quantitative inputs are the primitive M3 second
row and the already-proved N2 second row of the chosen impulse. -/
theorem mid_actual_translated_full_of_rows {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ : ℝ,0<h₀ ∧ ∀ r h : ℝ,0 < r → r ≤ h → h ≤ h₀ →
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤1→∀ c B ν : ℝ,0<c→c≤B→0<ν→
      ∀ w : ℝ→ℝ,Measurable w→(∀ u∈Icc 0 L,|w u|≤1)→
      ∀ δ : Phase→Phase→Pos,Measurable (Function.uncurry δ)→∀ G R : ℝ,0≤G→0≤R→
      let p := shlP T h α χ r f Φ s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
      let μ := vlasovMeasure f s
      (∀ i,∫ j,‖g i j‖^2 ∂μ≤G^2)→(∀ i,∫ k,‖U i k‖^2 ∂μ≤R^2)→
      let V := midTranslatedDerivativeKernel g U δ
      Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) ∧
      (∀ i k : Phase,∫ j,V i j k ∂μ=0) ∧
      (∫ q : Phase×Phase×Phase,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ)))≤(G*R)^2 := by
  obtain ⟨h₀,hh₀,H⟩ := mid_primitive_derivative_center hα hα2 hd hdhalf hdα hbase hframe hχ
  obtain ⟨K,hK,HK⟩ := mid_impulse_uniform hα.1 hbase hframe hχ
  refine ⟨min h₀ 1,lt_min hh₀ zero_lt_one,?_⟩
  intro r h hr hrh hh0 s hs L hL hL1 c B ν hc hcB hν w hw hwb δ hδ G R hG hR
  have hh : 0<h := hr.trans_le hrh
  have hh1 : h≤1 := hh0.trans (min_le_right _ _)
  have hhh : h≤h₀ := hh0.trans (min_le_left _ _)
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  obtain ⟨C,hC,HC⟩ := mid_primitive_reg_bound hα hbase hframe hχ hr
  obtain ⟨_,_,hgm,hgb⟩ := HC s hs h hh hh1
  have hgc := H r h hr hrh hhh s hs
  obtain ⟨hUm,_⟩ := mid_impulse_joint_measurable hα.1 hbase hframe hχ hs hL hL1 hc hcB hν w hw hwb
  dsimp only
  generalize he : shlP T h α χ r f Φ s = p at *
  intro hg hU
  let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
  let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
  have hUb (i k : Phase) : ‖U i k‖≤2*L*c^(-α) := (HK s hs L hL hL1 c B ν hc hcB hν w hw hwb i k).1
  obtain ⟨hm,_,hj,hfull⟩ := mid_translated_derivative_full_moment (μ:=μ) g U δ hgm hUm hδ hG hR
    (mul_nonneg hC hh.le) (by positivity : 0≤2*L*c^(-α)) hgb hUb hgc hg hU
  exact ⟨hm,hj,hfull⟩

end RieszChaos.ProofsB
