module

public import RieszChaos.ProofsB.Mid.MidLinearCenter
public import RieszChaos.ProofsB.Mid.MidImpulseCenterExact
public import RieszChaos.ProofsB.Mid.MidImpulseJointMeas

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Exact centering used by N4: the actual shifted primitive gradient
times true A/LU is centered in j for any j-independent shift, and
the unshifted product is centered in k. -/
theorem mid_shell_projection_center {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ : ℝ,0<h₀ ∧ ∀ r h : ℝ,0 < r → r ≤ h → h ≤ h₀ →
      ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤1→
      ∀ c B ν : ℝ,0<c→c≤B→0<ν→∀ w : ℝ→ℝ,Measurable w→(∀ u∈Icc 0 L,|w u|≤1)→
      let p := shlP T h α χ r f Φ s
      let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
      let μ := vlasovMeasure f s
      (∀ i k : Phase,∀ δ : Pos,∫ j,fderiv ℝ (fun v : Pos=>p (i.1,v) j) (i.2+δ) (U i k) ∂μ=0) ∧
      (∀ i j : Phase,∫ k,fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2 (U i k) ∂μ=0) := by
  obtain ⟨h₀,hh₀,H0⟩ := mid_primitive_derivative_center hα hα2 hd hdhalf hdα hbase hframe hχ
  obtain ⟨K,hK,HK⟩ := mid_impulse_uniform hα.1 hbase hframe hχ
  refine ⟨min h₀ 1,lt_min hh₀ zero_lt_one,?_⟩
  intro r h hr hrh hh0 s hs L hL hL1 c B ν hc hcB hν w hw hwb
  have hh : 0<h := hr.trans_le hrh
  have hhh : h≤h₀ := hh0.trans (min_le_left _ _)
  have hh1 : h≤1 := hh0.trans (min_le_right _ _)
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  obtain ⟨C,hC,HC⟩ := mid_primitive_reg_bound hα hbase hframe hχ hr
  obtain ⟨_,_,hDpm,hDpb⟩ := HC s hs h hh hh1
  have hcenter := H0 r h hr hrh hhh s hs
  obtain ⟨hUm,_⟩ := mid_impulse_joint_measurable hα.1 hbase hframe hχ hs hL hL1 hc hcB hν w hw hwb
  dsimp only
  generalize he : shlP T h α χ r f Φ s = p at *
  let U (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
  have hUI (i : Phase) : Integrable (U i) μ := (integrable_const (2*L*c^(-α))).mono'
    ((hUm.comp ((measurable_const (a:=i)).prodMk measurable_id)).aestronglyMeasurable)
    (ae_of_all _ fun k=>(HK s hs L hL hL1 c B ν hc hcB hν w hw hwb i k).1)
  have hD (i : Phase) : Integrable (fun j=>fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2) μ :=
    (integrable_const (C*h)).mono' ((hDpm.comp ((measurable_const (a:=i)).prodMk measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun j=>hDpb i j)
  constructor
  · intro i k δ
    exact mid_linear_center_apply _ (hD (i.1,i.2+δ)) (hcenter (i.1,i.2+δ)) (U i k)
  · intro i j
    exact mid_centered_vector_apply (U i) (hUI i)
      (mid_impulse_center_exact hα.1 hbase hframe hχ hs hL hL1 hc hcB hν w hw hwb i)
      (fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2)

end RieszChaos.ProofsB
