module

public import RieszChaos.ProofsB.Mid.MidVectorMoment

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory
open scoped Interval
set_option backward.isDefEq.respectTransparency false

/-- Exact second-order chord identity. The integral retains the whole
shifted path even when t is larger than the shell velocity width. -/
theorem mid_second_chord (g : Pos→Pos) (hg : ContDiff ℝ 2 g) (v t : Pos) :
    g (v+t)-g v-fderiv ℝ g v t =
      ∫ l in (0:ℝ)..1,(1-l) • (fderiv ℝ (fun z=>fderiv ℝ g z t) (v+l•t) t) := by
  let G : Pos→Pos := fun z=>fderiv ℝ g z t
  have hG : ContDiff ℝ 1 G := (hg.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  let P (l : ℝ) := g (v+l•t)+(1-l) • G (v+l•t)
  have hder (l : ℝ) : HasDerivAt P ((1-l) • fderiv ℝ G (v+l•t) t) l := by
    have hlin : HasDerivAt (fun l : ℝ=>v+l•t) t l := by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id l).smul_const t).const_add v
    have h₁ := (hg1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt l hlin
    have h₂ := (hG.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt l hlin
    have hclock : HasDerivAt (fun l : ℝ=>1-l) (-1) l := by
      have H := ((hasDerivAt_id l).neg).const_add (1:ℝ)
      convert H using 1
      funext x
      change 1-x=1+(-x)
      ring
    have H := h₁.add (hclock.smul h₂)
    convert H using 1
    · funext z; rfl
    change (1-l) • fderiv ℝ G (v+l•t) t =
      G (v+l•t)+((1-l) • fderiv ℝ G (v+l•t) t+(-1:ℝ) • G (v+l•t))
    rw [neg_one_smul]
    abel
  have hc0 : Continuous (fun l : ℝ=>v+l•t) := continuous_const.add (continuous_id.smul continuous_const)
  have hc1 : Continuous (fun l : ℝ=>fderiv ℝ G (v+l•t) t) :=
    ((hG.continuous_fderiv one_ne_zero).comp hc0).clm_apply continuous_const
  have hc : Continuous (fun l : ℝ=>(1-l) • fderiv ℝ G (v+l•t) t) :=
    (continuous_const.sub continuous_id').smul hc1
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun l _=>hder l) (hc.intervalIntegrable (μ:=volume) 0 1)
  rw [H]
  simp only [P,one_smul,sub_self,zero_smul,add_zero,sub_zero,zero_add]
  unfold G
  abel

end RieszChaos.ProofsB
