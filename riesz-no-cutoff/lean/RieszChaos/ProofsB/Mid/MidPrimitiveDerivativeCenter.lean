module

public import RieszChaos.ProofsB.Mid.MidScalarDerivativeCenter
public import RieszChaos.ProofsB.Mid.MidPrimitiveRegBound
public import RieszChaos.ProofsB.ShlM1Sup
public import RieszChaos.ProofsB.MshKernelFub

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

/-- Exact second-mark centering of the first velocity derivative of
the true shell primitive. In particular, shifting the first velocity
by any vector independent of j preserves the centering. -/
theorem mid_primitive_derivative_center {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdhalf : d<1/2) (hdα : d≤2-α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ h₀ : ℝ,0<h₀ ∧ ∀ r h : ℝ,0 < r → r ≤ h → h ≤ h₀ →
      ∀ s∈Icc 0 T,∀ i : Phase,
      (∫ j,fderiv ℝ (fun v : Pos=>shlP T h α χ r f Φ s (i.1,v) j) i.2 ∂(vlasovMeasure f s))=0 := by
  obtain ⟨h₀,hh₀,C,hC,H⟩ := shl_M1_sup_thm hα.1 hα2 hd hdα hdhalf hχ hbase hframe
  refine ⟨min h₀ 1,lt_min hh₀ zero_lt_one,?_⟩
  intro r h hr hrh hh0 s hs i
  have hhh : h≤h₀ := hh0.trans (min_le_left _ _)
  have hh1 : h≤1 := hh0.trans (min_le_right _ _)
  have hh : 0<h := hr.trans_le hrh
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := vlasovMeasure f s
  haveI : IsProbabilityMeasure μ := hbase.isProbabilityMeasure_vlasovMeasure hframe hs'
  obtain ⟨K,hK,HK⟩ := mid_primitive_reg_bound hα hbase hframe hχ hr
  obtain ⟨hp,hpm,hDpm,hDpb⟩ := HK s hs h hh hh1
  have hpb := H r h s hr hrh hhh hs
  have hprob : ∀ t∈profileTimeInterval T,IsProbabilityMeasure (vlasovMeasure f t) := fun t ht=>msh_mass hbase hframe ht
  have hcenter (i : Phase) : (∫ j,shlP T h α χ r f Φ s i j ∂μ)=0 := by
    exact mic_tri_centre_first hbase.hT hframe hh hprob
      (fun t ht w=>msh_shell_differentiableAt hα hbase hχ hr ht w)
      (fun t ht=>msh_shell_separatelyCentred hα hbase hχ hr ht) hs'
      (fun z'=>msh_shell_hfub hα hbase hframe hχ hr hh hs' z') i
  generalize he : shlP T h α χ r f Φ s = p at *
  exact mid_scalar_derivative_center (μ:=μ) (fun v j=>p (i.1,v) j)
    (fun v=>hpm.comp (measurable_const.prodMk measurable_id))
    (fun v j=>by rw [Real.norm_eq_abs]; exact hpb (i.1,v) j)
    (fun v j=>hp i.1 j v)
    (fun v=>hDpm.comp ((measurable_const (a := (i.1,v))).prodMk measurable_id))
    (fun v j=>hDpb (i.1,v) j)
    (fun v=>hcenter (i.1,v)) i.2

end RieszChaos.ProofsB
