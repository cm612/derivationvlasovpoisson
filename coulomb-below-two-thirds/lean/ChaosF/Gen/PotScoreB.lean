module

public import ChaosF.Gen.PotScoreA

/-! # Potential data, part B: the potential `h = -log f - gamma/2 |v|^2` (prefix `pts_`).

The score is `- grad_v log f`, so the potential whose gradient in `v` is `score f - gamma v` is
`h = -log f - gamma/2 |v|^2`.  `pts_pot_of_base` assembles `PotData` from base data and the velocity bounds; the clauses
`free` and `grad` come from `pts_free_bound` and `pts_grad_eq`, the clause `time` from `pts_time_clause`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Topology InnerProductSpace RepulsiveChaos
open scoped ContDiff

/-- The `i`-th phase derivative of a time slice of a `C^infty` function is `C^1` jointly in time and phase. -/
theorem pts_slice_iter {W : Set ℝ} (hW : IsOpen W) {G : ℝ × Phase → ℝ} (hG : ContDiffOn ℝ ∞ G (W ×ˢ univ))
    (i : ℕ) {t : ℝ} (ht : t ∈ W) (z : Phase) :
    iteratedFDeriv ℝ i (fun z : Phase => G (t, z)) z =
      (iteratedFDeriv ℝ i G (t, z)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ Phase) := by
  set s : Set (ℝ × Phase) := (fun y : ℝ × Phase => y + (t, 0)) ⁻¹' (W ×ˢ univ) with hsdef
  have hsopen : IsOpen s := (hW.prod isOpen_univ).preimage (continuous_id.add continuous_const)
  have hinr_open : IsOpen (ContinuousLinearMap.inr ℝ ℝ Phase ⁻¹' s) :=
    hsopen.preimage (ContinuousLinearMap.inr ℝ ℝ Phase).continuous
  have hK : ContDiffOn ℝ ∞ (fun y : ℝ × Phase => G (y + (t, 0))) s :=
    hG.comp (contDiff_id.add contDiff_const).contDiffOn (fun y hy => hy)
  have hzs : ContinuousLinearMap.inr ℝ ℝ Phase z ∈ s := by
    show ContinuousLinearMap.inr ℝ ℝ Phase z + (t, 0) ∈ W ×ˢ univ
    exact ⟨by simpa using ht, mem_univ _⟩
  have hz : z ∈ ContinuousLinearMap.inr ℝ ℝ Phase ⁻¹' s := hzs
  have hfun : (fun z : Phase => G (t, z)) =
      (fun y : ℝ × Phase => G (y + (t, 0))) ∘ ContinuousLinearMap.inr ℝ ℝ Phase := by
    funext w; simp
  have hinr : ContinuousLinearMap.inr ℝ ℝ Phase z + (t, 0) = (t, z) := by simp
  calc iteratedFDeriv ℝ i (fun z : Phase => G (t, z)) z
      = iteratedFDeriv ℝ i ((fun y : ℝ × Phase => G (y + (t, 0))) ∘ ContinuousLinearMap.inr ℝ ℝ Phase) z := by
        rw [hfun]
    _ = iteratedFDerivWithin ℝ i ((fun y : ℝ × Phase => G (y + (t, 0))) ∘ ContinuousLinearMap.inr ℝ ℝ Phase)
          (ContinuousLinearMap.inr ℝ ℝ Phase ⁻¹' s) z :=
        (iteratedFDerivWithin_of_isOpen i hinr_open hz).symm
    _ = (iteratedFDerivWithin ℝ i (fun y : ℝ × Phase => G (y + (t, 0))) s
          (ContinuousLinearMap.inr ℝ ℝ Phase z)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ Phase) :=
        ContinuousLinearMap.iteratedFDerivWithin_comp_right _ hK hsopen.uniqueDiffOn hinr_open.uniqueDiffOn hzs
          (by exact_mod_cast le_top)
    _ = (iteratedFDeriv ℝ i (fun y : ℝ × Phase => G (y + (t, 0))) (ContinuousLinearMap.inr ℝ ℝ Phase z)).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.inr ℝ ℝ Phase) := by
        rw [iteratedFDerivWithin_of_isOpen i hsopen hzs]
    _ = (iteratedFDeriv ℝ i G (t, z)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ Phase) := by
        rw [iteratedFDeriv_comp_add_right, hinr]

/-- The clause `time` of potential data: `i`-th phase derivatives are `C^1` jointly in time and phase. -/
theorem pts_time_clause {W : Set ℝ} (hW : IsOpen W) {G : ℝ × Phase → ℝ} (hG : ContDiffOn ℝ ∞ G (W ×ˢ univ))
    (i : ℕ) : ContDiffOn ℝ 1 (fun p : ℝ × Phase => iteratedFDeriv ℝ i (fun z : Phase => G (p.1, z)) p.2)
      (W ×ˢ univ) := by
  have hU : IsOpen (W ×ˢ (univ : Set Phase)) := hW.prod isOpen_univ
  have hD : ContDiffOn ℝ 1 (iteratedFDeriv ℝ i G) (W ×ˢ univ) := fun p hp =>
    ((hG.contDiffAt (hU.mem_nhds hp)).iteratedFDeriv_right (m := 1) (i := i)
      (by exact_mod_cast le_top)).contDiffWithinAt
  let Φ : ContinuousMultilinearMap ℝ (fun _ : Fin i => ℝ × Phase) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin i => Phase) ℝ :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => ContinuousLinearMap.inr ℝ ℝ Phase)
  have hC : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ (iteratedFDeriv ℝ i G p)) (W ×ˢ univ) :=
    Φ.contDiff.comp_contDiffOn hD
  refine hC.congr fun p hp => ?_
  exact pts_slice_iter hW hG i hp.1 p.2

/-- The gradient in `v` of `-log f - gamma/2 |v|^2` is `score f - gamma v`. -/
theorem pts_grad_eq {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (γ : ℝ) (x v : Pos) :
    gradient (fun w : Pos => -Real.log (f t (x, w)) - γ / 2 * ‖w‖ ^ 2) v = score f t (x, v) - γ • v := by
  have h1 : DifferentiableAt ℝ (fun w : Pos => ((t, (x, w)) : ℝ × Phase)) v :=
    (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)
  have hg : DifferentiableAt ℝ (fun w : Pos => Real.log (f t (x, w))) v :=
    DifferentiableAt.comp (g := pts_logf f) v ((pts_logf_at hf (q := (t, (x, v))) ht).differentiableAt (by simp)) h1
  have hn : HasFDerivAt (fun w : Pos => ‖w‖ ^ 2) (2 • innerSL ℝ v) v := by
    simpa using (hasFDerivAt_id v).norm_sq
  have hF : HasFDerivAt (fun w : Pos => -Real.log (f t (x, w)) - γ / 2 * ‖w‖ ^ 2)
      (-(fderiv ℝ (fun w : Pos => Real.log (f t (x, w))) v) - (γ / 2) • (2 • innerSL ℝ v)) v :=
    (hg.hasFDerivAt.neg).sub (hn.const_mul (γ / 2))
  have hsym : (toDual ℝ Pos).symm (innerSL ℝ v) = v := by
    rw [LinearIsometryEquiv.symm_apply_eq]; rfl
  have e2 : (γ / 2) • (2 • v) = γ • v := by
    module
  have hs : score f t (x, v) = -(toDual ℝ Pos).symm (fderiv ℝ (fun w : Pos => Real.log (f t (x, w))) v) := rfl
  unfold gradient
  rw [hF.fderiv, hs]
  simp only [map_sub, map_neg, map_smul, map_nsmul, hsym]
  rw [e2]

/-- The constant of the potential data of base data, depending on the constant `C` of the density and on `C₁`. -/
noncomputable def pts_C (C C₁ : ℝ) : ℝ := |C₁| + C ^ 2 + 2 * C

/-- Potential data of base data, with the velocity field `score f - gamma v` and potential `-log f - gamma/2 |v|^2`. -/
theorem pts_pot_of_base {γ T pad C C₁ c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f)
    (hv : VelData T pad C₁ (fun t z => score f t z - γ • z.2)) :
    PotData T pad (pts_C C C₁) (fun t z => -Real.log (f t z) - γ / 2 * ‖z.2‖ ^ 2)
      (fun t z => score f t z - γ • z.2) := by
  have hC : 0 ≤ C ^ 2 + 2 * C := add_nonneg (sq_nonneg C) (by linarith [hf.C_pos])
  have hCC : C₁ ≤ pts_C C C₁ := by unfold pts_C; linarith [le_abs_self C₁]
  have hfree : C ^ 2 + 2 * C ≤ pts_C C C₁ := by unfold pts_C; linarith [abs_nonneg C₁]
  have hGs : ContDiffOn ℝ ∞ (fun q : ℝ × Phase => -Real.log (f q.1 q.2) - γ / 2 * ‖q.2.2‖ ^ 2)
      (paddedWindow T pad ×ˢ univ) := by
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × Phase => γ / 2 * ‖q.2.2‖ ^ 2) (paddedWindow T pad ×ˢ univ) :=
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd))).contDiffOn
    exact (pts_logf_on hf).neg.sub h2
  exact
    { cont := hv.cont
      slice := hv.slice
      jets := fun t ht z j hj => (hv.jets t ht z j hj).trans hCC
      grad := fun t ht z => (pts_grad_eq hf ht γ z.1 z.2).symm
      smooth := fun t ht => (hGs.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z => ⟨ht, mem_univ _⟩))
      time := fun i _ => pts_time_clause isOpen_Ioo hGs i
      free := fun t ht x v => (pts_free_bound hf ht γ x v).trans hfree }

end ChaosF
