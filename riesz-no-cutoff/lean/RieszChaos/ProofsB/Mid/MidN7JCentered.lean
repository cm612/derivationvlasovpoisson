module
public import RieszChaos.ProofsB.Mid.MidN7J
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
/-- For first-mark derivative g, the j projection vanishes exactly,
including arbitrary translation of the first mark, since the force
is sourced at i and independent of j. -/
theorem mid_N7_j_centered {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g : Phase→Phase→Pos) (hgm : Measurable (Function.uncurry g))
    {B : ℝ} (hB : 0≤B) (hgb : ∀ i j,‖g i j‖≤B)
    (hgc : ∀ i,∫ j,g i j ∂μ=0)
    (i : Phase) (t F : Pos) :
    (∫ j,⟪g (i.1,i.2+t) j-g i j,F⟫_ℝ ∂μ)=0 := by
  have hi (i : Phase) : Integrable (g i) μ :=
    (integrable_const B).mono' (hgm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ (hgb i))
  simp_rw [real_inner_comm F]
  have hi' : Integrable (fun j=>g (i.1,i.2+t) j-g i j) μ := (hi (i.1,i.2+t)).sub (hi i)
  rw [integral_inner hi' F,integral_sub (hi (i.1,i.2+t)) (hi i),hgc,hgc,sub_self,inner_zero_right]
end RieszChaos.ProofsB
