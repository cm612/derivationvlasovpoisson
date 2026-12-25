module
public import RieszChaos.ProofsB.Mid.MidOuterKernelRegular
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
/-- Product-coordinate measurability of the actual vector kernel,
without unfolding a physical A or force in subsequent elaborations. -/
theorem mid_outer_kernel_joint (N : ℕ) (A g F : Phase→Phase→Pos) (sourceJ : Bool)
    (hAm : Measurable (Function.uncurry A)) (hgm : Measurable (Function.uncurry g)) (hFm : Measurable (Function.uncurry F)) :
    Measurable (fun q : Phase×Phase×Phase×Phase=>midOuterKernel N A g F sourceJ q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let V (q : Phase×Phase×Phase×Phase) := midOuterKernel N A g F sourceJ q.1 q.2.1 q.2.2.1 q.2.2.2
  have hmapA : Measurable (fun q : Phase×Phase×Phase×Phase=>(q.1,q.2.2.1)) := measurable_fst.prodMk measurable_snd.snd.fst
  have hmapg : Measurable (fun q : Phase×Phase×Phase×Phase=>(q.1,q.2.1)) := measurable_fst.prodMk measurable_snd.fst
  have ht : Measurable (fun q : Phase×Phase×Phase×Phase=>(N:ℝ)⁻¹•A q.1 q.2.2.1) := (measurable_const (a:=(N:ℝ)⁻¹)).smul (hAm.comp hmapA)
  have hshift : Measurable (fun q : Phase×Phase×Phase×Phase=>((q.1.1,q.1.2+(N:ℝ)⁻¹•A q.1 q.2.2.1),q.2.1)) :=
    (measurable_fst.fst.prodMk (measurable_fst.snd.add ht)).prodMk measurable_snd.fst
  have hmapF : Measurable (fun q : Phase×Phase×Phase×Phase=>(if sourceJ then q.2.1 else q.1,q.2.2.2)) := by
    cases sourceJ
    · exact measurable_fst.prodMk measurable_snd.snd.snd
    · exact measurable_snd.fst.prodMk measurable_snd.snd.snd
  exact ((hgm.comp hshift).sub (hgm.comp hmapg)).inner (hFm.comp hmapF)

theorem mid_outer_kernel_bound (N : ℕ) (A g F : Phase→Phase→Pos) (sourceJ : Bool)
    {B E : ℝ} (hB : 0≤B) (hE : 0≤E) (hgb : ∀ i j,‖g i j‖≤B) (hFb : ∀ i m,‖F i m‖≤E)
    (i j k m : Phase) : |midOuterKernel N A g F sourceJ i j k m|≤2*B*E :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_sub_le _ _).trans (by linarith [hgb (i.1,i.2+(N:ℝ)⁻¹•A i k) j,hgb i j]))
    (hFb _ _) (norm_nonneg _) (by positivity))
end RieszChaos.ProofsB
