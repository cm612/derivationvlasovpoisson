module
public import RieszChaos.ProofsB.Mid.MidN7Assembly
public import RieszChaos.ProofsB.Mid.MidRieszVector
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
/-- Actual N7 four-label vector kernel, with the two legitimate
force-source cases. The fourth coordinate remains centered. -/
noncomputable def midOuterKernel (N : ℕ) (A g F : Phase→Phase→Pos) (sourceJ : Bool)
    (i j k m : Phase) : ℝ :=
  ⟪g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j,F (if sourceJ then j else i) m⟫_ℝ

theorem mid_outer_kernel_regular {μ : Measure Phase} [IsProbabilityMeasure μ] (N : ℕ)
    (A g F : Phase→Phase→Pos) (sourceJ : Bool)
    (hAm : Measurable (Function.uncurry A)) (hgm : Measurable (Function.uncurry g)) (hFm : Measurable (Function.uncurry F))
    {B E : ℝ} (hB : 0≤B) (hE : 0≤E) (hgb : ∀ i j,‖g i j‖≤B) (hFb : ∀ i m,‖F i m‖≤E)
    (hFc : ∀ i,∫ m,F i m ∂μ=0) :
    MidRegular (fun z : Fin 4→Phase=>midOuterKernel N A g F sourceJ (z 0) (z 1) (z 2) (z 3)) ∧
    (∀ i j k,∫ m,midOuterKernel N A g F sourceJ i j k m ∂μ=0) := by
  let V (z : Fin 4→Phase) := midOuterKernel N A g F sourceJ (z 0) (z 1) (z 2) (z 3)
  have hmapA : Measurable (fun z : Fin 4→Phase=>(z 0,z 2)) := (measurable_pi_apply 0).prodMk (measurable_pi_apply 2)
  have hmapg : Measurable (fun z : Fin 4→Phase=>(z 0,z 1)) := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hA' : Measurable (fun z : Fin 4→Phase=>A (z 0) (z 2)) := hAm.comp hmapA
  have ht : Measurable (fun z : Fin 4→Phase=>(N:ℝ)⁻¹•A (z 0) (z 2)) := (measurable_const (a:=(N:ℝ)⁻¹)).smul hA'
  have hshift : Measurable (fun z : Fin 4→Phase=>(((z 0).1,(z 0).2+(N:ℝ)⁻¹•A (z 0) (z 2)),z 1)) :=
    ((measurable_pi_apply 0).fst.prodMk ((measurable_pi_apply 0).snd.add ht)).prodMk (measurable_pi_apply 1)
  have hF : Measurable (fun z : Fin 4→Phase=>(if sourceJ then z 1 else z 0,z 3)) := by
    cases sourceJ
    · exact (measurable_pi_apply 0).prodMk (measurable_pi_apply 3)
    · exact (measurable_pi_apply 1).prodMk (measurable_pi_apply 3)
  have hm : Measurable V := ((hgm.comp hshift).sub (hgm.comp hmapg)).inner (hFm.comp hF)
  refine ⟨⟨hm,2*B*E,by positivity,?_⟩,?_⟩
  · intro z
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ((norm_sub_le _ _).trans ?_) (hFb _ _) (norm_nonneg _) (by positivity))
    linarith [hgb ((z 0).1,(z 0).2+(N:ℝ)⁻¹•A (z 0) (z 2)) (z 1),hgb (z 0) (z 1)]
  · intro i j k
    let a := if sourceJ then j else i
    have hmF : Measurable (F a) := hFm.comp (measurable_const.prodMk measurable_id)
    have hI : Integrable (F a) μ := (integrable_const E).mono' hmF.aestronglyMeasurable (ae_of_all _ (hFb a))
    unfold midOuterKernel
    rw [integral_inner hI,hFc,inner_zero_right]
end RieszChaos.ProofsB
