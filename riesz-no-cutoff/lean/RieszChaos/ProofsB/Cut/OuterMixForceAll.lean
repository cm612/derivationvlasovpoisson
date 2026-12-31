module

public import RieszChaos.ProofsB.Cut.OuterMixForce
public import RieszChaos.ProofsB.Cut.CoulSliceField

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs


set_option maxHeartbeats 680000 in
theorem cut_outer_mix_force_all (D : CutTrial)
    {N : ℕ} (hn : 1 ≤ N) {s : ℝ} (hs : s ∈ profileTimeInterval D.T) (hf : ∀ z, 0 ≤ D.F N s z)
    {a r : ℝ} (ha : 0 < a) (har : a ≤ r) :
    let F := cut_outer_mix_force D N a r s
    let μ := vlasovMeasure (D.F N) s
    Measurable (Function.uncurry F) ∧
    (∀ x y, ‖F x y‖ ≤ 2*(a^(-D.α)+r^(-D.α))) ∧
    ∀ x, Integrable (fun z => F x (position z)) μ ∧ (∫ z, F x (position z) ∂μ) = 0 := by
  intro F μ
  have hbound (x : Pos) : ‖cut_annulus D.α D.χ a r x‖ ≤ a^(-D.α)+r^(-D.α) :=
    (norm_sub_le _ _).trans (add_le_add (pr_regKernel_bound D.hα D.hχ ha x)
      (pr_regKernel_bound D.hα D.hχ (ha.trans_le har) x))
  have ht := hs
  haveI : IsProbabilityMeasure μ := D.prob N hn s ht
  let J (x y : Pos) := cut_annulus D.α D.χ a r (x-y)
  have hJ : Measurable (Function.uncurry J) :=
    (cut_annulus_smooth (α:=D.α) D.hχ ha har).continuous.measurable.comp
      (measurable_fst.sub measurable_snd)
  have hi (x : Pos) : Integrable (fun z => J x (position z)) μ :=
    (integrable_const _).mono'
      (hJ.comp (show Measurable (fun z : Phase => (x,position z)) from measurable_const.prodMk measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun z => hbound (x-position z))
  let M (x : Pos) := ∫ z, J x (position z) ∂μ
  have he (x y : Pos) : F x y = J x y - M x := by
    have h := cut_slice_kernel_fubini (D.meas N hn s ht) hf (J x) (hi x)
    exact congrArg (fun v => J x y - v) h.symm
  have hm : Measurable M := by
    have heq : M = cut_annulus_field D.α D.χ a r (D.F N) s := funext fun x =>
      cut_slice_kernel_fubini (D.meas N hn s ht) hf (J x) (hi x)
    rw [heq]
    exact cut_slice_kernel_measurable (D.meas N hn s ht)
      (cut_annulus_smooth (α:=D.α) D.hχ ha har).continuous.measurable
  refine ⟨?_,?_,?_⟩
  · have h : Function.uncurry F = fun p : Pos × Pos => J p.1 p.2 - M p.1 := funext fun p => he _ _
    rw [h]
    exact hJ.sub (hm.comp measurable_fst)
  · intro x y
    have hb : ‖M x‖ ≤ a^(-D.α)+r^(-D.α) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      exact (integral_mono (hi x).norm (integrable_const _) (fun _ =>
        hbound _)).trans_eq (by simp)
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add (hbound _) hb).trans_eq ?_)
    ring
  · intro x
    simp_rw [he]
    refine ⟨(hi x).sub (integrable_const _),?_⟩
    rw [integral_sub (hi x) (integrable_const _)]
    simp [M]

end RieszChaos.ProofsB
