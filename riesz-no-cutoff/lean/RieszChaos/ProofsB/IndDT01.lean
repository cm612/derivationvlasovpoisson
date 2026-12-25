module

public import RieszChaos.ProofsB.IndDSplit
public import RieszChaos.ProofsB.IndDCentre
public import RieszChaos.ProofsB.IndIntDeriv
public import RieszChaos.ProofsB.MshPair

@[expose] public section

/-!
# The force kernel `g_ij` and the first two bounds of `eq:independent` (`IndDT01`)

* `indd_shlP_differentiable`: joint differentiability of `shlP` on `Phase × Phase`.
* `indd_partial_apply`: the velocity derivative `shlGrad`-functional equals `ind_g` on velocities,
  hence `‖ind_g z z' v‖ ≤ shlGrad z z' · ‖v‖` (`indd_ind_g_le`).
-/

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Joint differentiability of the triangular shell average on `Phase × Phase`. -/
lemma indd_shlP_differentiable {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ) (hr : 0 < r) (hh : 0 < h)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Differentiable ℝ (fun q : Phase × Phase => shlP T h α χ r f Φ s q.1 q.2) := by
  have hT : 0 < T := hbase.hT
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hβc := msh_shell_continuousOn hα hbase hχ hr
  have hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
      DifferentiableAt ℝ (fun q : Phase × Phase => shellSymmetrisedKernel α χ r f t q.1 q.2) w :=
    fun t ht w => msh_shell_differentiableAt hα hbase hχ hr ht w
  have hβpg := msh_shell_fderiv_continuousOn hα hbase hχ hr
  intro w
  exact msh_micTri_differentiableAt hT hframe hh hβc hβd hβpg hs' w

/-- The velocity-direction functional `ind_g` is the derivative of the joint function in
the direction `((0, v), 0)`. -/
lemma indd_ind_g_eq {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} (hG : Differentiable ℝ (fun q : Phase × Phase => shlP T h α χ r f Φ s q.1 q.2))
    (z z' : Phase) (v : Pos) :
    ind_g T h α χ r f Φ s z z' v =
      fderiv ℝ (fun q : Phase × Phase => shlP T h α χ r f Φ s q.1 q.2) (z, z') ((0, v), 0) := by
  have := ind_fderiv_fst_eq hG z z' (0, v)
  exact this

/-- The velocity derivative of `w ↦ shlP (pos z, w) z'` is `ind_g z z'` on velocities. -/
lemma indd_partial_apply {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} (hG : Differentiable ℝ (fun q : Phase × Phase => shlP T h α χ r f Φ s q.1 q.2))
    (z z' : Phase) (v : Pos) :
    fderiv ℝ (fun w : Pos => shlP T h α χ r f Φ s (position z, w) z') (velocity z) v =
      ind_g T h α χ r f Φ s z z' v := by
  rw [indd_ind_g_eq hG z z' v]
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
  have hfun : (fun w : Pos => shlP T h α χ r f Φ s (position z, w) z') =
      (fun q : Phase × Phase => shlP T h α χ r f Φ s q.1 q.2) ∘
        (fun w : Pos => ((position z, w), z')) := rfl
  rw [hfun, hfd, ContinuousLinearMap.comp_apply, hL]
  rfl

/-- **Velocity bound of the force kernel.** `‖g_ij(v)‖ ≤ shlGrad_ij ‖v‖`. -/
lemma indd_ind_g_le {α T h r : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {χ : ℝ → ℝ} {s : ℝ} (hG : Differentiable ℝ (fun q : Phase × Phase => shlP T h α χ r f Φ s q.1 q.2))
    (z z' : Phase) (v : Pos) :
    ‖ind_g T h α χ r f Φ s z z' v‖ ≤ shlGrad T h α χ r f Φ s z z' * ‖v‖ := by
  rw [← indd_partial_apply hG z z' v]
  exact (fderiv ℝ (fun w : Pos => shlP T h α χ r f Φ s (position z, w) z') (velocity z)).le_opNorm v

end RieszChaos.ProofsB
