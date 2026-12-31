module

public import RieszChaos.ProofsB.Cut.OuterAnnulusGradIntegral
public import RieszChaos.ProofsB.IndDT01
public import RieszChaos.ProofsB.IndDbMeas

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs

local instance : ContinuousSMul ℝ Phase := Prod.continuousSMul
local instance : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul

noncomputable def cut_outer_annulus_primitive (T h α : ℝ) (χ : ℝ → ℝ) (a r : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) : Phase → Phase → ℝ :=
  micTriKernel T h (bKernel (cut_annulus_pair α χ a r f)) Φ s

noncomputable def cut_outer_annulus_g (T h α : ℝ) (χ : ℝ → ℝ) (a r : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (z w : Phase) : Pos →L[ℝ] ℝ :=
  (fderiv ℝ (fun y : Phase => cut_outer_annulus_primitive T h α χ a r f Φ s y w) z).comp
    (ContinuousLinearMap.inr ℝ Pos Pos)

noncomputable def cut_outer_annulus_sliced_grad (T h α : ℝ) (χ : ℝ → ℝ) (a r : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (z w : Phase) : ℝ :=
  ‖fderiv ℝ (fun v : Pos => cut_outer_annulus_primitive T h α χ a r f Φ s (position z,v) w)
    (velocity z)‖

lemma cut_outer_annulus_primitive_diff {α T h a r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) (ha : 0 < a) (har : a ≤ r) (hh : 0 < h)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Differentiable ℝ (fun q : Phase × Phase => cut_outer_annulus_primitive T h α χ a r f Φ s q.1 q.2) := by
  have hT : 0 < T := hbase.hT
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hβc := cut_outer_annulus_continuousOn hα hbase hχ ha har
  have hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) t q.1 q.2) w :=
    fun t ht w => (cut_outer_annulus_hasFDerivAt hα hbase hχ ha har ht w).differentiableAt
  have hβpg := cut_outer_annulus_fderiv_continuousOn hα hbase hχ ha har
  intro w
  exact msh_micTri_differentiableAt hT hframe hh hβc hβd hβpg hs' w

/-- The velocity-direction functional `ind_g` is the derivative of the joint function in
the direction `((0, v), 0)`. -/
lemma cut_outer_annulus_g_eq {α T h a r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} (hG : Differentiable ℝ (fun q : Phase × Phase => cut_outer_annulus_primitive T h α χ a r f Φ s q.1 q.2))
    (z z' : Phase) (v : Pos) :
    cut_outer_annulus_g T h α χ a r f Φ s z z' v =
      fderiv ℝ (fun q : Phase × Phase => cut_outer_annulus_primitive T h α χ a r f Φ s q.1 q.2) (z, z') ((0, v), 0) := by
  have := ind_fderiv_fst_eq hG z z' (0, v)
  exact this

set_option maxHeartbeats 450000 in
/-- The velocity derivative of `w ↦ shlP (pos z, w) z'` is `ind_g z z'` on velocities. -/
lemma cut_outer_annulus_partial_apply {α T h a r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} (hG : Differentiable ℝ (fun q : Phase × Phase => cut_outer_annulus_primitive T h α χ a r f Φ s q.1 q.2))
    (z z' : Phase) (v : Pos) :
    fderiv ℝ (fun w : Pos => cut_outer_annulus_primitive T h α χ a r f Φ s (position z, w) z') (velocity z) v =
      cut_outer_annulus_g T h α χ a r f Φ s z z' v := by
  rw [cut_outer_annulus_g_eq hG z z' v]
  set L : Pos →L[ℝ] Phase × Phase :=
    ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)).prod 0 with hL
  have hφ : HasFDerivAt (fun w : Pos => ((position z, w), z')) L (velocity z) := by
    have h1 : HasFDerivAt (fun w : Pos => (position z, w))
        ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos)) (velocity z) :=
      (hasFDerivAt_const (position z) (velocity z)).prodMk (hasFDerivAt_id (velocity z))
    exact h1.prodMk (hasFDerivAt_const z' (velocity z))
  have hGz := (hG (z, z')).hasFDerivAt
  have hcomp := hGz.comp (velocity z) hφ
  have hfd := hcomp.fderiv
  have hfun : (fun w : Pos => cut_outer_annulus_primitive T h α χ a r f Φ s (position z, w) z') =
      (fun q : Phase × Phase => cut_outer_annulus_primitive T h α χ a r f Φ s q.1 q.2) ∘
        (fun w : Pos => ((position z, w), z')) := rfl
  rw [hfun, hfd, ContinuousLinearMap.comp_apply, hL]
  rfl

/-- **Velocity bound of the force kernel.** `‖g_ij(v)‖ ≤ shlGrad_ij ‖v‖`. -/
lemma cut_outer_annulus_g_le {α T h a r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} (hG : Differentiable ℝ (fun q : Phase × Phase => cut_outer_annulus_primitive T h α χ a r f Φ s q.1 q.2))
    (z z' : Phase) (v : Pos) :
    ‖cut_outer_annulus_g T h α χ a r f Φ s z z' v‖ ≤ cut_outer_annulus_sliced_grad T h α χ a r f Φ s z z' * ‖v‖ := by
  rw [← cut_outer_annulus_partial_apply hG z z' v]
  exact (fderiv ℝ (fun w : Pos => cut_outer_annulus_primitive T h α χ a r f Φ s (position z, w) z') (velocity z)).le_opNorm v


theorem cut_outer_annulus_sliced_eq {α T h a r : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ profileTimeInterval T)
    (hG : Differentiable ℝ (fun p : Phase × Phase =>
      cut_outer_annulus_primitive T h α χ a r f Φ s p.1 p.2))
    (z w : Phase) :
    cut_outer_annulus_sliced_grad T h α χ a r f Φ s z w =
      cut_outer_annulus_grad T h α χ a r f Φ s z w := by
  let β := bKernel (cut_annulus_pair α χ a r f)
  have hfun : (fun p : Phase × Phase => cut_outer_annulus_primitive T h α χ a r f Φ s p.1 p.2) =
      fun p : Phase × Phase => ∫ u in (0 : ℝ)..h, mshF T h β Φ s p u :=
    funext fun p => mshF_eq_micTri hs p
  unfold cut_outer_annulus_sliced_grad cut_outer_annulus_grad
  rw [← hfun]
  congr 1
  ext v
  exact (cut_outer_annulus_partial_apply hG z w v).trans (cut_outer_annulus_g_eq hG z w v)

theorem cut_outer_annulus_sliced_meas {α T h a r : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {s : ℝ}
    (hG : Differentiable ℝ (fun p : Phase × Phase =>
      cut_outer_annulus_primitive T h α χ a r f Φ s p.1 p.2)) :
    Measurable (Function.uncurry (cut_outer_annulus_sliced_grad T h α χ a r f Φ s)) :=
  (inddb_shl_partial_gen hG.continuous).norm

theorem cut_outer_annulus_g_meas {α T h a r : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} {s : ℝ}
    (hG : Differentiable ℝ (fun p : Phase × Phase =>
      cut_outer_annulus_primitive T h α χ a r f Φ s p.1 p.2)) :
    Measurable (fun q : Phase × Phase × Pos => cut_outer_annulus_g T h α χ a r f Φ s q.1 q.2.1 q.2.2) := by
  let E (q : Phase × Phase × Pos) : (Phase × Phase) × Pos := ((q.1,q.2.1),q.2.2)
  have hv : Measurable E :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  have hM := (inddb_fderiv_apply_gen hG.continuous).comp hv
  exact hM

end RieszChaos.ProofsB
