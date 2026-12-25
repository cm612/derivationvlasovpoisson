module

public import ChaosF.Final.Proofs.ThdA

/-! # Part F, thermal data (`I:thermal`): log-Lipschitz bound and the potential class (D3, D4)

* D3, the bound `LogLipX` of `log f_t`, is `ThermalData.logLipX'` in `ThdK`.
* `thd_vel_thermal` (D4, velocity bounds): `s = score f - gamma v` satisfies `VelData` (proved, `VelData.of_thermal`).
* `thd_pot_thermal` (D4): `h = -log f - (gamma/2)|v|^2`, `s = score f - gamma v`, `grad_v h = s` (proved),
  `h` smooth on each slice (proved), the joint `C^1` clause `time` (OPEN, see `thd_pot_time`) and the clause `free`
  (OPEN, see `thd_pot_free`).  Remark: `free` does NOT need D3.  The Vlasov equation gives `D_free d_v log f = -d_x log f
  - E.grad_v d_v log f`, hence `D_free d_v^2 log f = -d_x d_v log f - d_x d_v log f - E.grad_v^3 log f`, all bounded by the
  jets of order `<= 3` of `s` (`thermal_score_derivatives`, `field_derivatives`); the `d_x`-derivatives of the score are
  among those jets.
-/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The potential whose velocity gradient is the thermal velocity field: `h = -log f - (gamma/2)|v|^2`. -/
noncomputable def thdH (γ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  -Real.log (f t z) - γ / 2 * ‖z.2‖ ^ 2

/-- Thermal velocity field `s = score f - gamma v`. -/
theorem thd_vel_thermal {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) :
    VelData T pad C (fun t z => score f t z - γ • z.2) :=
  VelData.of_thermal hf

/-- The slices of the datum are `C^infty` on the padded window. -/
theorem thd_slice_contDiff {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : ContDiff ℝ ∞ (f t) := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  apply contDiff_iff_contDiffAt.2
  intro z
  exact (hf.smooth.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ z⟩)).comp z (contDiffAt_const.prodMk contDiffAt_id)

/-- `h_t = -log f_t - (gamma/2)|v|^2` is `C^infty` on each slice. -/
theorem thd_H_smooth {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : ContDiff ℝ ∞ (thdH γ f t) := by
  have hs := thd_slice_contDiff hf ht
  have hpos : ∀ z : Phase, f t z ≠ 0 := fun z => (hf.positive t ht z).ne'
  exact ((hs.log hpos).neg).sub ((contDiff_const (c := γ / 2)).mul ((contDiff_norm_sq ℝ).comp contDiff_snd))

/-- The gradient identity `s = grad_v h` of the clause `grad` of `PotData`. -/
theorem thd_H_grad {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) :
    score f t z - γ • z.2 = gradient (fun v : Pos => thdH γ f t (z.1, v)) z.2 := by
  have hs := thd_slice_contDiff hf ht
  have hx : ContDiff ℝ ∞ (fun v : Pos => f t (z.1, v)) := hs.comp (contDiff_const.prodMk contDiff_id)
  have hlog : ContDiff ℝ ∞ (fun v : Pos => Real.log (f t (z.1, v))) :=
    hx.log (fun v => (hf.positive t ht _).ne')
  have hGd : HasFDerivAt (fun v : Pos => Real.log (f t (z.1, v)))
      (fderiv ℝ (fun v : Pos => Real.log (f t (z.1, v))) z.2) z.2 :=
    (hlog.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hH : HasFDerivAt (fun v : Pos => thdH γ f t (z.1, v))
      (-(fderiv ℝ (fun v : Pos => Real.log (f t (z.1, v))) z.2) - (γ / 2) • (2 • innerSL ℝ z.2)) z.2 :=
    hGd.neg.sub ((hasStrictFDerivAt_norm_sq z.2).hasFDerivAt.const_mul (γ / 2))
  have hsc : gradient (fun v : Pos => Real.log (f t (z.1, v))) z.2 = -score f t z := by
    simp [score]
  have hg : HasGradientAt (fun v : Pos => thdH γ f t (z.1, v)) (score f t z - γ • z.2) z.2 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hH.congr_fderiv ?_
    ext y
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, ← inner_gradient_left, hsc]
    ring
  exact hg.gradient.symm

/-- The slice `z |-> Lambda(t,z)` of a function that is `C^infty` on an open set: its iterated derivatives are the
joint ones composed with the inclusion `z |-> (t,z)` (local form, via the linear map `inr`). -/
theorem thd_slice_iter {Λ : ℝ × Phase → ℝ} {U : Set (ℝ × Phase)} (hU : IsOpen U)
    (hΛ : ContDiffOn ℝ ∞ Λ U) {t : ℝ} {z : Phase} (hz : (t, z) ∈ U) (i : ℕ) :
    iteratedFDeriv ℝ i (fun w : Phase => Λ (t, w)) z =
      (iteratedFDeriv ℝ i Λ (t, z)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ Phase) := by
  set a : ℝ × Phase := (t, 0) with ha
  set g : Phase →L[ℝ] ℝ × Phase := ContinuousLinearMap.inr ℝ ℝ Phase with hg
  set G : ℝ × Phase → ℝ := fun y => Λ (a + y) with hG
  set s : Set (ℝ × Phase) := (fun y => a + y) ⁻¹' U with hs
  have hsopen : IsOpen s := hU.preimage (continuous_const.add continuous_id)
  have hGc : ContDiffOn ℝ ∞ G s := hΛ.comp (contDiffOn_const.add contDiffOn_id) (fun y hy => hy)
  have hzs : g z ∈ s := by
    show a + g z ∈ U
    have : a + g z = (t, z) := by simp [ha, hg]
    rw [this]; exact hz
  have hgs : g ⁻¹' s ∈ 𝓝 z := (hsopen.preimage g.continuous).mem_nhds hzs
  have key := ContinuousLinearMap.iteratedFDerivWithin_comp_right g hGc hsopen.uniqueDiffOn
    (hsopen.preimage g.continuous).uniqueDiffOn hzs (i := i) (by simp)
  rw [iteratedFDerivWithin_of_isOpen i (hsopen.preimage g.continuous) (mem_preimage.2 hzs),
    iteratedFDerivWithin_of_isOpen i hsopen hzs] at key
  have h1 : (fun w : Phase => Λ (t, w)) = G ∘ g := by
    funext w; simp [hG, hg, ha]
  have h2 : iteratedFDeriv ℝ i G (g z) = iteratedFDeriv ℝ i Λ (t, z) := by
    rw [hG, iteratedFDeriv_comp_add_left]
    congr 1
    simp [ha, hg]
  rw [h1, key, h2]
/-- D4, clause `time` of `PotData` (joint `C^1` of the derivatives of order `<= 2` of `h` in the velocity).
Proved: the slice derivatives are the joint derivatives composed with the inclusion `z |-> (t,z)`
(`thd_slice_iter`), and the joint ones are `C^1` by `ContDiffAt.iteratedFDeriv_right`. -/
theorem thd_pot_time {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) :
    ∀ i ≤ 2, ContDiffOn ℝ 1 (fun p : ℝ × Phase => iteratedFDeriv ℝ i (thdH γ f p.1) p.2)
      (paddedWindow T pad ×ˢ (univ : Set Phase)) := by
  intro i hi p hp
  set U := paddedWindow T pad ×ˢ (univ : Set Phase) with hUdef
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  set Λ : ℝ × Phase → ℝ := fun q => thdH γ f q.1 q.2 with hΛdef
  have hΛc : ContDiffOn ℝ ∞ Λ U := by
    have hl : ContDiffOn ℝ ∞ (fun q : ℝ × Phase => Real.log (f q.1 q.2)) U :=
      hf.smooth.log (fun q hq => (hf.positive q.1 hq.1 q.2).ne')
    have hn : ContDiffOn ℝ ∞ (fun q : ℝ × Phase => ‖q.2.2‖ ^ 2) U :=
      ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd)).contDiffOn
    exact (hl.neg).sub ((contDiffOn_const (c := γ / 2)).mul hn)
  have hi' : ((i : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  -- the local identity on the window
  have hEq : (fun q : ℝ × Phase => iteratedFDeriv ℝ i (thdH γ f q.1) q.2) =ᶠ[𝓝 p]
      (fun q : ℝ × Phase => (iteratedFDeriv ℝ i Λ q).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ Phase)) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact thd_slice_iter hU hΛc hq i
  have hiter : ContDiffAt ℝ 1 (iteratedFDeriv ℝ i Λ) p :=
    ((hΛc.contDiffAt (hU.mem_nhds hp)).iteratedFDeriv_right (m := 1) (by exact_mod_cast le_top))
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin i => ℝ × Phase) ℝ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin i => Phase) ℝ :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i => ContinuousLinearMap.inr ℝ ℝ Phase)
  have hL : ContDiffAt ℝ 1 (fun q : ℝ × Phase => L (iteratedFDeriv ℝ i Λ q)) p :=
    ContDiffAt.comp p L.contDiff.contDiffAt hiter
  exact (hL.congr_of_eventuallyEq hEq).contDiffWithinAt

end ChaosF.Thd
