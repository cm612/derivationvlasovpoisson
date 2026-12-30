module

public import RieszChaos.ProofsB.E4Inc.E4IncPhysDefs
public import RieszChaos.Proofs.RegKernelFlow
public import RieszChaos.ProofsB.E3Grad.PhysicalGradMeas
public import RieszChaos.ProofsB.M2L2Minkowski

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
variable {Φ : ℝ → ℝ → Phase → Phase}

/-- Uniform Lipschitz bound for the backward characteristic `Φ 0 t` on
`[0,T0]`. -/
theorem soft_backward_flow_dist_le
    (hf : SoftProfileCoulomb T0 f) (hframe : IsSoftVlasovFrameOn T0 f Φ)
    (hT0 : 0 < T0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      dist (Φ 0 t z) (Φ 0 t z') ≤ M * dist z z' := by
  obtain ⟨L, hL0, hL⟩ := hf.field_boundedLipschitz.lipschitz
  have hC0 : 0 ≤ max 1 (2 * L) := le_max_of_le_left zero_le_one
  have hK : ((max 1 (2 * L)).toNNReal : ℝ) = max 1 (2 * L) := Real.coe_toNNReal _ hC0
  have hfield : ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      ‖rieszField 2 f t (position z) - rieszField 2 f t (position z')‖ ≤
        L * phaseDist z z' := by
    intro t ht z z'
    have h := hL t ht z z'
    simpa [kernelRieszField, rieszField] using h
  have hvLip : ∀ t ∈ softTimeInterval T0,
      LipschitzOnWith (max 1 (2 * L)).toNNReal (vlasovField 2 f t) univ := by
    intro t ht
    refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
    rw [hK, dist_eq_norm, dist_eq_norm]
    exact rk_vlasovField_lipschitz hL0 (fun a b => hfield t ht a b) x y
  refine ⟨Real.exp (max 1 (2 * L) * T0), Real.exp_nonneg _, ?_⟩
  intro t ht z z'
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  rcases eq_or_lt_of_le ht.1 with ht0 | htpos
  · subst ht0
    rw [hframe.identity 0 h0 z, hframe.identity 0 h0 z']
    have h1 : (1 : ℝ) ≤ Real.exp (max 1 (2 * L) * T0) :=
      Real.one_le_exp (mul_nonneg hC0 hT0.le)
    calc dist z z' = 1 * dist z z' := (one_mul _).symm
      _ ≤ Real.exp (max 1 (2 * L) * T0) * dist z z' :=
          mul_le_mul_of_nonneg_right h1 dist_nonneg
  · have hmem : ∀ r ∈ Icc (0 : ℝ) t, t - r ∈ softTimeInterval T0 := by
      intro r hr
      exact ⟨by linarith [hr.2], by linarith [ht.2, hr.1]⟩
    have hcont : ∀ w : Phase,
        ContinuousOn (fun r : ℝ => Φ (t - r) t w) (Icc 0 t) := by
      intro w
      have hc := hframe.contDiffOn.continuousOn
      have hmap : ContinuousOn (fun r : ℝ => (t - r, Φ 0 t w)) (Icc 0 t) :=
        ((continuous_const.sub continuous_id).continuousOn).prodMk
          continuous_const.continuousOn
      have hcomp := hc.comp hmap (fun r hr => ⟨hmem r hr, mem_univ _⟩)
      refine hcomp.congr (fun r hr => ?_)
      exact (hframe.composition (t - r) (hmem r hr) 0 h0 t ht w).symm
    have hder : ∀ w : Phase, ∀ r ∈ Ico (0 : ℝ) t,
        HasDerivWithinAt (fun r : ℝ => Φ (t - r) t w)
          (-(vlasovField 2 f (t - r) (Φ (t - r) t w))) (Ici r) r := by
      intro w r hr
      have hs : t - r ∈ softTimeInterval T0 :=
        hmem r ⟨hr.1, le_of_lt hr.2⟩
      have hd : HasDerivWithinAt (fun σ : ℝ => Φ σ t w)
          (vlasovField 2 f (t - r) (Φ (t - r) t w)) (softTimeInterval T0) (t - r) :=
        hframe.deriv (t - r) hs t ht w
      have hmemLE : softTimeInterval T0 ∈ 𝓝[Iic (t - r)] (t - r) := by
        have hmem' : t - r ∈ Ioc (0 : ℝ) T0 :=
          ⟨by linarith [hr.2], by linarith [ht.2, hr.1]⟩
        have h := Icc_mem_nhdsLE_of_mem (a := (0 : ℝ)) (c := T0) hmem'
        simpa [softTimeInterval] using h
      have hd' : HasDerivWithinAt (fun σ : ℝ => Φ σ t w)
          (vlasovField 2 f (t - r) (Φ (t - r) t w)) (Iic (t - r)) (t - r) :=
        hd.mono_of_mem_nhdsWithin hmemLE
      have hsub : HasDerivWithinAt (fun ρ : ℝ => t - ρ) (-1 : ℝ) (Ici r) r := by
        have h0' : HasDerivAt (fun ρ : ℝ => t - ρ) (-1 : ℝ) r := by
          have h := (hasDerivAt_id r).const_sub t
          simpa using h
        exact h0'.hasDerivWithinAt
      have hmaps : MapsTo (fun ρ : ℝ => t - ρ) (Ici r) (Iic (t - r)) := by
        intro ρ hρ
        simp only [Set.mem_Ici] at hρ
        simp only [Set.mem_Iic]
        linarith
      have hcomp := HasDerivWithinAt.scomp r hd' hsub hmaps
      simpa [Function.comp_def, neg_one_smul] using hcomp
    have hvLip' : ∀ r ∈ Ico (0 : ℝ) t,
        LipschitzOnWith (max 1 (2 * L)).toNNReal
          (fun x : Phase => -(vlasovField 2 f (t - r) x)) univ := by
      intro r hr
      have hs : t - r ∈ softTimeInterval T0 := hmem r ⟨hr.1, le_of_lt hr.2⟩
      refine (LipschitzWith.of_dist_le_mul (fun x y => ?_)).lipschitzOnWith
      rw [hK, dist_eq_norm, dist_eq_norm]
      have h := rk_vlasovField_lipschitz (α := 2) hL0
        (fun a b => hfield (t - r) hs a b) x y
      rw [show -(vlasovField 2 f (t - r) x) - -(vlasovField 2 f (t - r) y)
        = -(vlasovField 2 f (t - r) x - vlasovField 2 f (t - r) y) by abel, norm_neg]
      exact h
    have ha : dist (Φ (t - 0) t z) (Φ (t - 0) t z') ≤ dist z z' := by
      rw [sub_zero, hframe.identity t ht z, hframe.identity t ht z']
    have hg := dist_le_of_trajectories_ODE_of_mem (s := fun _ => univ)
      (v := fun r x => -(vlasovField 2 f (t - r) x))
      (K := (max 1 (2 * L)).toNNReal) (a := 0) (b := t)
      (f := fun r => Φ (t - r) t z) (g := fun r => Φ (t - r) t z')
      (δ := dist z z') hvLip' (hcont z) (hder z) (fun _ _ => mem_univ _)
      (hcont z') (hder z') (fun _ _ => mem_univ _) ha
    have hres := hg t ⟨le_of_lt htpos, le_rfl⟩
    rw [sub_self, sub_zero] at hres
    have hexp : Real.exp ((max 1 (2 * L)).toNNReal * t) ≤
        Real.exp (max 1 (2 * L) * T0) := by
      apply Real.exp_le_exp.mpr
      rw [hK]
      nlinarith [ht.2, hC0, htpos]
    have hd0 : 0 ≤ dist z z' := dist_nonneg
    calc dist (Φ 0 t z) (Φ 0 t z')
        ≤ dist z z' * Real.exp ((max 1 (2 * L)).toNNReal * t) := hres
      _ ≤ dist z z' * Real.exp (max 1 (2 * L) * T0) :=
          mul_le_mul_of_nonneg_left hexp hd0
      _ = Real.exp (max 1 (2 * L) * T0) * dist z z' := by ring

/-- Uniform derivative bound for the backward characteristic `Φ 0 t` on
`[0,T0]`. -/
theorem soft_backward_flow_fderiv_bound
    (hf : SoftProfileCoulomb T0 f) (hframe : IsSoftVlasovFrameOn T0 f Φ)
    (hT0 : 0 < T0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := soft_backward_flow_dist_le hf hframe hT0
  refine ⟨M, hM0, fun t ht z => ?_⟩
  have hLip : LipschitzWith M.toNNReal (fun w : Phase => Φ 0 t w) := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.coe_toNNReal _ hM0]
    exact hM t ht x y
  have h := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) (x₀ := z) hLip
  calc ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤ (M.toNNReal : ℝ) := h
    _ = M := Real.coe_toNNReal _ hM0

lemma norm_gradient_eq_fderiv_pos (u : Pos → ℝ) (v : Pos) :
    ‖gradient u v‖ = ‖fderiv ℝ u v‖ := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ Pos).symm.norm_map _

lemma phiBackward_slice_contDiff
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    ContDiff ℝ 1 (fun w : Phase => D.Φ 0 s w) := by
  have h := D.frame.contDiffOn_backward
  have hc : ContDiffOn ℝ 1 (fun w : Phase => D.Φ 0 s w) (Set.univ : Set Phase) :=
    ContDiffOn.comp (g := fun p : ℝ × Phase => D.Φ 0 p.1 p.2)
      (f := fun w : Phase => ((s, w) : ℝ × Phase))
      (t := softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
      (s := (Set.univ : Set Phase)) h
      (contDiffOn_const.prodMk contDiffOn_id) (fun w _ => ⟨hs, mem_univ _⟩)
  exact contDiffOn_univ.mp hc

/-- Pointwise chain-rule bound: the velocity gradient of the physical
increment kernel is controlled by the first-variable phase gradient of the
canonical difference kernel at the backward characteristic, with the
backward-flow derivative constant `M`. -/
theorem beG_physIncrementKernel_norm_le_grad
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) {M : ℝ}
    (hM : ∀ w : Phase, ‖fderiv ℝ (fun z : Phase => D.Φ 0 s z) w‖ ≤ M)
    (z z' : Phase) :
    ‖beG (physIncrementKernel D N s t t') z z'‖ ≤
      M * gradNormKernel (qKernelD D N s t t')
        (D.Φ 0 s z) (D.Φ 0 s z') := by
  let φ : Phase → Phase := fun w => D.Φ 0 s w
  let Kpair : Phase × Phase → ℝ := fun p => qKernelD D N s t t' p.1 p.2
  let F : Phase → ℝ := fun w => Kpair (w, φ z')
  have hKcd : ContDiff ℝ 1 Kpair := qKernelD_contDiff_phase D hs ht ht'
  have hKd : Differentiable ℝ Kpair := hKcd.differentiable one_ne_zero
  have hφcd : ContDiff ℝ 1 φ := phiBackward_slice_contDiff D hs
  have hφd : Differentiable ℝ φ := hφcd.differentiable one_ne_zero
  -- derivative of the fixed-second-slot slice `F`
  have hFderiv : fderiv ℝ F (φ z) =
      (fderiv ℝ Kpair (φ z, φ z')).comp (ContinuousLinearMap.inl ℝ Phase Phase) := by
    have hlin : HasFDerivAt (fun w : Phase => (w, φ z'))
        (ContinuousLinearMap.inl ℝ Phase Phase) (φ z) := by
      simpa [ContinuousLinearMap.inl] using
        (hasFDerivAt_id (φ z)).prodMk (hasFDerivAt_const (φ z') (φ z))
    exact ((hKd (φ z, φ z')).hasFDerivAt.comp (φ z) hlin).fderiv
  -- the velocity slice of `physIncrementKernel`
  let g : Pos → ℝ := fun v => physIncrementKernel D N s t t' (z.1, v) z'
  have hgfun : g = fun v : Pos => F (φ (z.1, v)) := by
    funext v
    rfl
  have hψderiv : fderiv ℝ (fun v : Pos => φ (z.1, v)) z.2 =
      (fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
    have hlin : HasFDerivAt (fun v : Pos => ((z.1, v) : Phase))
        (ContinuousLinearMap.inr ℝ Pos Pos) z.2 := by
      simpa using hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2
    have hcomp := ((hφd z).hasFDerivAt.comp z.2 hlin)
    exact hcomp.fderiv
  have hgderiv : fderiv ℝ g z.2 =
      (fderiv ℝ F (φ z)).comp (fderiv ℝ (fun v : Pos => φ (z.1, v)) z.2) := by
    have hFd : DifferentiableAt ℝ F (φ z) :=
      (hKd (φ z, φ z')).comp (φ z) (differentiableAt_id.prodMk (differentiableAt_const (φ z')))
    have hψd : DifferentiableAt ℝ (fun v : Pos => φ (z.1, v)) z.2 := by
      have hlin : DifferentiableAt ℝ (fun v : Pos => ((z.1, v) : Phase)) z.2 :=
        (differentiableAt_const z.1).prodMk differentiableAt_id
      exact (hφd z).comp z.2 hlin
    have h := fderiv_comp z.2 hFd hψd
    have hfun : g = F ∘ (fun v : Pos => φ (z.1, v)) := hgfun
    rw [hfun, h]
  have hFnorm : ‖fderiv ℝ F (φ z)‖ =
      gradNormKernel (qKernelD D N s t t') (φ z) (φ z') := rfl
  have hψnorm : ‖fderiv ℝ (fun v : Pos => φ (z.1, v)) z.2‖ ≤ M := by
    rw [hψderiv]
    calc ‖(fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
        ≤ ‖fderiv ℝ φ z‖ * ‖ContinuousLinearMap.inr ℝ Pos Pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M * 1 := by
          have hinr : ‖(ContinuousLinearMap.inr ℝ Pos Pos : Pos →L[ℝ] Phase)‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun h => ?_)
            simp [ContinuousLinearMap.inr]
          exact mul_le_mul (hM z) hinr (norm_nonneg _) (le_trans (norm_nonneg _) (hM z))
      _ = M := mul_one _
  calc ‖beG (physIncrementKernel D N s t t') z z'‖
      = ‖gradient g z.2‖ := rfl
    _ = ‖fderiv ℝ g z.2‖ := norm_gradient_eq_fderiv_pos g z.2
    _ = ‖(fderiv ℝ F (φ z)).comp
          (fderiv ℝ (fun v : Pos => φ (z.1, v)) z.2)‖ := by rw [hgderiv]
    _ ≤ ‖fderiv ℝ F (φ z)‖ *
          ‖fderiv ℝ (fun v : Pos => φ (z.1, v)) z.2‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ gradNormKernel (qKernelD D N s t t') (φ z) (φ z') * M := by
        rw [hFnorm]
        exact mul_le_mul_of_nonneg_left hψnorm (norm_nonneg _)
    _ = M * gradNormKernel (qKernelD D N s t t') (D.Φ 0 s z) (D.Φ 0 s z') := by
        rw [mul_comm]

/-- Pointwise first-variable gradient bound for the canonical difference
kernel from the record bound `Pkernel_phase_deriv_bounded`. -/
lemma qKernelD_gradNormKernel_le
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (w w' : Phase) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧
      gradNormKernel (qKernelD D N s t t') w w' ≤
        2 * Cp / (softCutoffScale σ N) ^ 3 := by
  obtain ⟨Cp0, hCp0, hCp⟩ := D.ops.Pkernel_phase_deriv_bounded
  refine ⟨Cp0, hCp0, ?_⟩
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have h1 : ‖fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2)
      (w, w')‖ ≤ Cp0 / softCutoffScale σ N ^ 3 := hCp N hN s hs t' ht' w w'
  have h2 : ‖fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
      (w, w')‖ ≤ Cp0 / softCutoffScale σ N ^ 3 := hCp N hN s hs t ht w w'
  have hpair : fderiv ℝ (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) (w, w') =
      fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) (w, w') -
        fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) (w, w') := by
    have h1d : DifferentiableAt ℝ
        (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) (w, w') :=
      ((D.ops.Pkernel_phase_contDiff N s hs t' ht').differentiable one_ne_zero) (w, w')
    have h2d : DifferentiableAt ℝ
        (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) (w, w') :=
      ((D.ops.Pkernel_phase_contDiff N s hs t ht).differentiable one_ne_zero) (w, w')
    have hsub := fderiv_sub h1d h2d
    have hfun : (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) =
        (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) -
          (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) := by
      funext p; rfl
    rw [hfun, hsub]
  have hslice : gradNormKernel (qKernelD D N s t t') w w' =
      ‖(fderiv ℝ (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) (w, w')).comp
        (ContinuousLinearMap.inl ℝ Phase Phase)‖ := by
    unfold gradNormKernel
    have hKd : DifferentiableAt ℝ
        (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) (w, w') := by
      have hcd := qKernelD_contDiff_phase D (N := N) hs ht ht'
      exact (hcd.differentiable one_ne_zero) (w, w')
    have hlin : HasFDerivAt (fun x : Phase => (x, w'))
        (ContinuousLinearMap.inl ℝ Phase Phase) w := by
      simpa [ContinuousLinearMap.inl] using
        (hasFDerivAt_id w).prodMk (hasFDerivAt_const w' w)
    have hcomp := hKd.hasFDerivAt.comp w hlin
    exact congrArg norm hcomp.fderiv
  rw [hslice, hpair]
  have hinl : ‖(ContinuousLinearMap.inl ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun h => ?_)
    simp [ContinuousLinearMap.inl]
  calc ‖(fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) (w, w') -
          fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) (w, w')).comp
          (ContinuousLinearMap.inl ℝ Phase Phase)‖
      ≤ ‖fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) (w, w') -
          fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) (w, w')‖ *
          ‖ContinuousLinearMap.inl ℝ Phase Phase‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (Cp0 / softCutoffScale σ N ^ 3 + Cp0 / softCutoffScale σ N ^ 3) * 1 := by
        apply mul_le_mul
        · exact (norm_sub_le _ _).trans (add_le_add h1 h2)
        · exact hinl
        · exact norm_nonneg _
        · exact add_nonneg (div_nonneg hCp0 (pow_nonneg hd0.le 3))
            (div_nonneg hCp0 (pow_nonneg hd0.le 3))
    _ = 2 * Cp0 / softCutoffScale σ N ^ 3 := by ring

/-- Uniform pointwise bound on `‖beG Q‖` for the physical increment kernel,
with the `C d^{-3}` scale from `Pkernel_phase_deriv_bounded` and the uniform
backward-flow derivative bound. -/
theorem physIncrementKernel_beG_bound
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      ∀ t' ∈ softTimeInterval T0, ∀ z z' : Phase,
        ‖beG (physIncrementKernel D N s t t') z z'‖ ≤
          C / (softCutoffScale σ N) ^ 3 := by
  obtain ⟨M, hM0, hMback⟩ :=
    soft_backward_flow_fderiv_bound D.base.limiting D.frame D.base.hT0
  obtain ⟨Cp0, hCp00, hCp0⟩ := D.ops.Pkernel_phase_deriv_bounded
  refine ⟨2 * M * Cp0, mul_nonneg (mul_nonneg (by norm_num) hM0) hCp00,
    fun s hs t ht t' ht' z z' => ?_⟩
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  have hM : ∀ w : Phase, ‖fderiv ℝ (fun z : Phase => D.Φ 0 s z) w‖ ≤ M :=
    hMback s hs
  have hgrad := beG_physIncrementKernel_norm_le_grad D hN hs ht ht' hM z z'
  have hslice : gradNormKernel (qKernelD D N s t t') (D.Φ 0 s z) (D.Φ 0 s z') ≤
      2 * Cp0 / (softCutoffScale σ N) ^ 3 := by
    -- direct slice bound from the two `Pkernel_phase_deriv_bounded` terms
    have h1 : ‖fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2)
        (D.Φ 0 s z, D.Φ 0 s z')‖ ≤ Cp0 / softCutoffScale σ N ^ 3 :=
      hCp0 N hN s hs t' ht' _ _
    have h2 : ‖fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
        (D.Φ 0 s z, D.Φ 0 s z')‖ ≤ Cp0 / softCutoffScale σ N ^ 3 :=
      hCp0 N hN s hs t ht _ _
    have hpair : fderiv ℝ (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
        (D.Φ 0 s z, D.Φ 0 s z') =
        fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2)
            (D.Φ 0 s z, D.Φ 0 s z') -
          fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
            (D.Φ 0 s z, D.Φ 0 s z') := by
      have h1d : DifferentiableAt ℝ
          (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2)
          (D.Φ 0 s z, D.Φ 0 s z') :=
        ((D.ops.Pkernel_phase_contDiff N s hs t' ht').differentiable one_ne_zero) _
      have h2d : DifferentiableAt ℝ
          (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
          (D.Φ 0 s z, D.Φ 0 s z') :=
        ((D.ops.Pkernel_phase_contDiff N s hs t ht).differentiable one_ne_zero) _
      have hsub := fderiv_sub h1d h2d
      have hfun : (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) =
          (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) -
            (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) := by
        funext p; rfl
      rw [hfun, hsub]
    have hslice_eq : gradNormKernel (qKernelD D N s t t')
        (D.Φ 0 s z) (D.Φ 0 s z') =
        ‖(fderiv ℝ (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
            (D.Φ 0 s z, D.Φ 0 s z')).comp (ContinuousLinearMap.inl ℝ Phase Phase)‖ := by
      unfold gradNormKernel
      have hKd : DifferentiableAt ℝ
          (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
          (D.Φ 0 s z, D.Φ 0 s z') :=
        ((qKernelD_contDiff_phase D (N := N) hs ht ht').differentiable one_ne_zero) _
      have hlin : HasFDerivAt (fun x : Phase => (x, D.Φ 0 s z'))
          (ContinuousLinearMap.inl ℝ Phase Phase) (D.Φ 0 s z) := by
        simpa [ContinuousLinearMap.inl] using
          (hasFDerivAt_id (D.Φ 0 s z)).prodMk
            (hasFDerivAt_const (D.Φ 0 s z') (D.Φ 0 s z))
      have hcomp := hKd.hasFDerivAt.comp (D.Φ 0 s z) hlin
      exact congrArg norm hcomp.fderiv
    rw [hslice_eq, hpair]
    have hinl : ‖(ContinuousLinearMap.inl ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun h => ?_)
      simp [ContinuousLinearMap.inl]
    calc ‖(fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2)
            (D.Φ 0 s z, D.Φ 0 s z') -
          fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
            (D.Φ 0 s z, D.Φ 0 s z')).comp (ContinuousLinearMap.inl ℝ Phase Phase)‖
        ≤ _ * ‖ContinuousLinearMap.inl ℝ Phase Phase‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (Cp0 / softCutoffScale σ N ^ 3 + Cp0 / softCutoffScale σ N ^ 3) * 1 := by
          apply mul_le_mul
          · exact (norm_sub_le _ _).trans (add_le_add h1 h2)
          · exact hinl
          · exact norm_nonneg _
          · exact add_nonneg (div_nonneg hCp00 (pow_nonneg hd0.le 3))
              (div_nonneg hCp00 (pow_nonneg hd0.le 3))
      _ = 2 * Cp0 / softCutoffScale σ N ^ 3 := by ring
  calc ‖beG (physIncrementKernel D N s t t') z z'‖
      ≤ M * gradNormKernel (qKernelD D N s t t') (D.Φ 0 s z) (D.Φ 0 s z') := hgrad
    _ ≤ M * (2 * Cp0 / (softCutoffScale σ N) ^ 3) := by
        exact mul_le_mul_of_nonneg_left hslice hM0
    _ = 2 * M * Cp0 / (softCutoffScale σ N) ^ 3 := by ring

/-- Measurability in the phase pair of the first-variable gradient norm of
`qKernelD`, from the clamped physical gradient measurability lemma. -/
lemma measurable_gradNormKernel_qKernelD
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase =>
      gradNormKernel (qKernelD D N s t t') p.1 p.2) := by
  have h := (qKernelDclamp_gradNormKernel_measurable_param (D := D) (N := N)).comp
    (f := fun p : Phase × Phase => ((((s, t), t'), p) : (((ℝ × ℝ) × ℝ) × (Phase × Phase))))
    (measurable_const.prodMk measurable_id)
  have heq : (fun p : Phase × Phase => gradNormKernel (qKernelD D N s t t') p.1 p.2) =
      fun p : Phase × Phase => gradNormKernel (qKernelDclamp D N s t t') p.1 p.2 := by
    funext p
    rw [qKernelDclamp_eq_qKernelD D N hs ht ht']
  rw [heq]
  exact h


end RieszChaos.ProofsB.E4Inc
