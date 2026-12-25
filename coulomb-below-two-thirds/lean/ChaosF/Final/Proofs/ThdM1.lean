module

public import ChaosF.Final.Proofs.ThdH2
public import ChaosF.Final.Proofs.ThdF3
public import ChaosF.Final.Proofs.FluxHesA
public import ChaosF.Final.Proofs.ThdA

/-! # Thermal Hessian bound, step M1: calculus of `l = log f` and of the field, for `ThermalData`.

Copies of the `ChaosData` lemmas of `FluxHesA`/`FluxHesB` (`flh_*`) with `ThermalData` in place of `ChaosData`.
* `thd_E_c2`: the field `E_t` is `C^2` in `x` (from `DensData` only, as `RepulsiveChaos.field_contDiff_two`).
* `thd_DE_bound`, `thd_D2E_bound`, `thd_DE_lip`: bounds of `DE` and its Lipschitz constant.
* `thd_A_bound`, `thd_A_lip`: the bounded part `A = score - gamma v` of the score is bounded and Lipschitz.
* `thd_flh_*`, `thd_a_hasDeriv`, `thd_g_hasDeriv`: the transport identities along the reference flow.
* `thd_DE_symm`: the derivative of the field is symmetric (`E = -grad pot`). -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ}

/-- The field of a density is `C^2` in the position (`RepulsiveChaos.field_contDiff_two` for `DensData`). -/
theorem thd_E_c2 (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ContDiff ℝ 2 (E f t) := by
  have hg : ContDiff ℝ 4 (f t) := by
    have hmap : ContDiffOn ℝ 4 (fun z : Phase => ((t, z) : ℝ × Phase)) (univ : Set Phase) :=
      ((contDiff_const (c := t)).prodMk contDiff_id).contDiffOn
    have h := ContDiffOn.comp (s := (univ : Set Phase)) (t := paddedWindow T pad ×ˢ (univ : Set Phase))
      hf.smooth4 hmap (fun z _ => (⟨ht, mem_univ _⟩ : (t, z) ∈ paddedWindow T pad ×ˢ (univ : Set Phase)))
    exact contDiffOn_univ.mp h
  have hb : ∀ z : Phase, ∀ j : ℕ, j ≤ 2 →
      ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) :=
    fun z j hj => hf.density_derivatives t ht z j (by omega)
  have hint : Integrable (f t) (volume : Measure Phase) := (hf.probability t ht).1
  have key := RepulsiveChaos.kernelConv_of_slice_C2 hf.C_pos hf.c_pos (f t) hg hb hint
  exact key

/-- `|E_t(x)| <= C` for thermal data. -/
theorem thd_DE_bound (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (x : Pos) :
    ‖fderiv ℝ (E f t) x‖ ≤ C := by
  have h := hf.field_derivatives t ht (x, 0) 1 (by norm_num)
  simp only [norm_iteratedFDeriv_one] at h
  exact h

/-- `|D^2 E_t(x)| <= C` for thermal data. -/
theorem thd_D2E_bound (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (x : Pos) :
    ‖fderiv ℝ (fderiv ℝ (E f t)) x‖ ≤ C := by
  have e2 : ‖fderiv ℝ (fderiv ℝ (E f t)) x‖ = ‖iteratedFDeriv ℝ 2 (E f t) x‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  rw [e2]
  exact hf.field_derivatives t ht (x, 0) 2 (by norm_num)

/-- The derivative of the field is Lipschitz in the position. -/
theorem thd_DE_lip (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (x x' : Pos) :
    ‖fderiv ℝ (E f t) x - fderiv ℝ (E f t) x'‖ ≤ C * ‖x - x'‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ (E f t))
    (fun y _ => (((thd_E_c2 hf.toDensData ht).fderiv_right (m := 1)
      (by norm_num)).differentiable (by norm_num)) y)
    (fun y _ => thd_D2E_bound hf ht y) convex_univ (mem_univ _) (mem_univ _)

/-- The bounded part `A = score - gamma v` of the score is bounded by `C`. -/
theorem thd_A_bound (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ‖score f t z - γ • z.2‖ ≤ C := by
  have h := hf.thermal_score_derivatives t ht z 0 (Nat.zero_le _)
  simpa only [norm_iteratedFDeriv_zero] using h

/-- `A` is differentiable in the phase variable. -/
theorem thd_A_diff (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    DifferentiableAt ℝ (fun w : Phase => score f t w - γ • w.2) z := by
  have hS := gen_score_contDiffOn hf.toDensData
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := isOpen_Ioo.prod isOpen_univ
  have hcd : ContDiffAt ℝ 3 (fun p : ℝ × Phase => score f p.1 p.2) (t, z) :=
    hS.contDiffAt (hopen.mem_nhds ⟨ht, mem_univ _⟩)
  have hsl : DifferentiableAt ℝ (fun w : Phase => ((t, w) : ℝ × Phase)) z :=
    (differentiableAt_const t).prodMk differentiableAt_id
  have h1 : DifferentiableAt ℝ (fun w : Phase => score f t w) z :=
    (hcd.differentiableAt (by norm_num)).comp z hsl
  exact h1.sub ((differentiable_snd.const_smul γ) z)

/-- `A` is `C`-Lipschitz on the phase space. -/
theorem thd_A_lip (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z z' : Phase) :
    ‖(score f t z - γ • z.2) - (score f t z' - γ • z'.2)‖ ≤ C * ‖z - z'‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun w : Phase => score f t w - γ • w.2)
    (fun y _ => thd_A_diff hf ht y)
    (fun y _ => by
      have h := hf.thermal_score_derivatives t ht y 1 (by norm_num)
      simpa only [norm_iteratedFDeriv_one] using h)
    convex_univ (mem_univ _) (mem_univ _)

/-! ## The transport identities for `l = log f` (copies of `FluxHesA`, `ThermalData`) -/

theorem thd_flh_F (hf : ThermalData γ T pad C c f) {p : ℝ × Phase} (hp : p ∈ ChaosF.Proofs.flhW T pad) :
    ContDiffAt ℝ 2 (fun q : ℝ × Phase => f q.1 q.2) p :=
  (hf.smooth.contDiffAt ((ChaosF.Proofs.flhW_open T pad).mem_nhds hp)).of_le (by norm_cast)

theorem thd_flh_contDiffAt (hf : ThermalData γ T pad C c f) {p : ℝ × Phase}
    (hp : p ∈ ChaosF.Proofs.flhW T pad) : ContDiffAt ℝ 2 (ChaosF.Proofs.flhL f) p :=
  (thd_flh_F hf hp).log (hf.positive p.1 (ChaosF.Proofs.flh_t hp) p.2).ne'

theorem thd_flh_L1 (hf : ThermalData γ T pad C c f) {p : ℝ × Phase} (hp : p ∈ ChaosF.Proofs.flhW T pad) :
    fderiv ℝ (ChaosF.Proofs.flhL f) p (1, (p.2.2, E f p.1 p.2.1)) = 0 := by
  have hd : HasFDerivAt (fun q : ℝ × Phase => f q.1 q.2) (fderiv ℝ (fun q : ℝ × Phase => f q.1 q.2) p) p :=
    ((thd_flh_F hf hp).differentiableAt (by norm_num)).hasFDerivAt
  have hlog := hd.log (hf.positive p.1 (ChaosF.Proofs.flh_t hp) p.2).ne'
  have hL : ChaosF.Proofs.flhL f = fun q : ℝ × Phase => Real.log (f q.1 q.2) := rfl
  have heq := hf.equation p.1 (ChaosF.Proofs.flh_t hp) p.2
  rw [Prod.mk.eta] at heq
  rw [hL, hlog.fderiv]
  simp [heq]

theorem thd_flh_D_hasFDeriv (hf : ThermalData γ T pad C c f) {p : ℝ × Phase}
    (hp : p ∈ ChaosF.Proofs.flhW T pad) :
    HasFDerivAt (fderiv ℝ (ChaosF.Proofs.flhL f)) (fderiv ℝ (fderiv ℝ (ChaosF.Proofs.flhL f)) p) p :=
  ((thd_flh_contDiffAt hf hp).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt

theorem thd_flh_L2 (hf : ThermalData γ T pad C c f) {p : ℝ × Phase}
    (hp : p ∈ ChaosF.Proofs.flhW T pad) (w : Phase) :
    fderiv ℝ (fderiv ℝ (ChaosF.Proofs.flhL f)) p (0, w) (1, (p.2.2, E f p.1 p.2.1))
      + fderiv ℝ (ChaosF.Proofs.flhL f) p (0, (w.2, fderiv ℝ (E f p.1) p.2.1 w.1)) = 0 := by
  have hE : ContDiff ℝ 2 (E f p.1) := thd_E_c2 hf.toDensData (ChaosF.Proofs.flh_t hp)
  set γ' : ℝ → ℝ × Phase := fun ε => (p.1, p.2 + ε • w) with hγdef
  have hγ0 : γ' 0 = p := by simp [hγdef]
  have hγ : HasDerivAt γ' (0, w) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => p.2 + ε • w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add p.2
    exact (hasDerivAt_const (0:ℝ) p.1).prodMk h1
  have hD : HasFDerivAt (fderiv ℝ (ChaosF.Proofs.flhL f)) (fderiv ℝ (fderiv ℝ (ChaosF.Proofs.flhL f)) p) (γ' 0) := by
    rw [hγ0]; exact thd_flh_D_hasFDeriv hf hp
  have hc := hD.comp_hasDerivAt (0:ℝ) hγ
  have h2 : HasDerivAt (fun ε : ℝ => p.2.2 + ε • w.2) w.2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w.2).const_add p.2.2
  have h3 : HasDerivAt (fun ε : ℝ => p.2.1 + ε • w.1) w.1 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w.1).const_add p.2.1
  have h4 : HasDerivAt (fun ε : ℝ => E f p.1 (p.2.1 + ε • w.1)) (fderiv ℝ (E f p.1) p.2.1 w.1) 0 :=
    ((hE.differentiable (by norm_num)) p.2.1).hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) h3 (by simp)
  have hU : HasDerivAt (fun ε : ℝ => ((1:ℝ), (p.2.2 + ε • w.2, E f p.1 (p.2.1 + ε • w.1))))
      ((0:ℝ), (w.2, fderiv ℝ (E f p.1) p.2.1 w.1)) 0 :=
    (hasDerivAt_const (0:ℝ) (1:ℝ)).prodMk (h2.prodMk h4)
  have hψ := hc.clm_apply hU
  have hzero : HasDerivAt (fun ε : ℝ => fderiv ℝ (ChaosF.Proofs.flhL f) (γ' ε)
      (1, (p.2.2 + ε • w.2, E f p.1 (p.2.1 + ε • w.1)))) 0 0 := by
    have hfun : (fun ε : ℝ => fderiv ℝ (ChaosF.Proofs.flhL f) (γ' ε)
        (1, (p.2.2 + ε • w.2, E f p.1 (p.2.1 + ε • w.1)))) = fun _ => (0:ℝ) := by
      funext ε
      exact thd_flh_L1 hf (ChaosF.Proofs.flhW_mk (ChaosF.Proofs.flh_t hp) _)
    rw [hfun]
    exact hasDerivAt_const _ _
  have key := hψ.unique hzero
  simp only [Function.comp_apply, hγ0, zero_smul, add_zero] at key
  exact key

theorem thd_flh_L3 (hf : ThermalData γ T pad C c f) {p : ℝ × Phase}
    (hp : p ∈ ChaosF.Proofs.flhW T pad) (u u' : ℝ × Phase) :
    fderiv ℝ (fderiv ℝ (ChaosF.Proofs.flhL f)) p u u' = fderiv ℝ (fderiv ℝ (ChaosF.Proofs.flhL f)) p u' u :=
  ContDiffAt.isSymmSndFDerivAt (thd_flh_contDiffAt hf hp)
    (by rw [minSmoothness_of_isRCLikeNormedField]) u u'

theorem thd_flh_v (hf : ThermalData γ T pad C c f) {p : ℝ × Phase}
    (hp : p ∈ ChaosF.Proofs.flhW T pad) (e : Pos) :
    fderiv ℝ (ChaosF.Proofs.flhL f) p (0, (0, e)) = -inner ℝ (score f p.1 p.2) e := by
  have hGd : HasFDerivAt (fun v : Pos => ((p.1, (p.2.1, v)) : ℝ × Phase))
      ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) p.2.2 :=
    (hasFDerivAt_const p.1 p.2.2).prodMk ((hasFDerivAt_const p.2.1 p.2.2).prodMk (hasFDerivAt_id p.2.2))
  have hd : HasFDerivAt (ChaosF.Proofs.flhL f) (fderiv ℝ (ChaosF.Proofs.flhL f) p) (p.1, (p.2.1, p.2.2)) := by
    rw [Prod.mk.eta]
    exact (thd_flh_contDiffAt hf hp).differentiableAt (by norm_num) |>.hasFDerivAt
  have hcomp := hd.comp p.2.2 hGd
  have hfd : fderiv ℝ (fun v : Pos => Real.log (f p.1 (p.2.1, v))) p.2.2
      = (fderiv ℝ (ChaosF.Proofs.flhL f) p).comp ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod
          (ContinuousLinearMap.id ℝ Pos))) := hcomp.fderiv
  rw [show score f p.1 p.2 = -gradient (fun v : Pos => Real.log (f p.1 (p.2.1, v))) p.2.2 from rfl,
    inner_neg_left, neg_neg, gradient, InnerProductSpace.toDual_symm_apply, hfd]
  simp

/-- `a_z(u) = l'(u, phi_u z)(0,(0,e))` has derivative `-g_z(u)` along the reference flow (thermal data). -/
theorem thd_a_hasDeriv (hf : ThermalData γ T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (z : Phase) (e : Pos) :
    HasDerivAt (fun u : ℝ => fderiv ℝ (ChaosF.Proofs.flhL f) (u, φ u 0 z) (0, (0, e)))
      (-(fderiv ℝ (ChaosF.Proofs.flhL f) (s, φ s 0 z) (0, (e, 0)))) s := by
  have h0 : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  have hγ : HasDerivAt (fun u : ℝ => (u, φ u 0 z)) ((1:ℝ), ((φ s 0 z).2, E f s (φ s 0 z).1)) s :=
    (hasDerivAt_id' s).prodMk (hφ.deriv 0 h0 s hs z)
  have hp : (s, φ s 0 z) ∈ ChaosF.Proofs.flhW T pad := ChaosF.Proofs.flhW_mk hs _
  have hD : HasDerivAt (fun u : ℝ => fderiv ℝ (ChaosF.Proofs.flhL f) (u, φ u 0 z))
      (fderiv ℝ (fderiv ℝ (ChaosF.Proofs.flhL f)) (s, φ s 0 z) ((1:ℝ), ((φ s 0 z).2, E f s (φ s 0 z).1))) s :=
    (thd_flh_D_hasFDeriv hf hp).comp_hasDerivAt s hγ
  have hA := hD.clm_apply (hasDerivAt_const s ((0:ℝ), ((0:Pos), e)))
  have hL3 := thd_flh_L3 hf hp (1, ((φ s 0 z).2, E f s (φ s 0 z).1)) (0, (0, e))
  have hL2 := thd_flh_L2 hf hp (0, e)
  dsimp only at hL2
  simp only [map_zero] at hL2
  convert hA using 1
  simp only [map_zero, add_zero]
  rw [hL3]
  exact (eq_neg_of_add_eq_zero_left hL2).symm

/-- `g_z(u) = l'(u, phi_u z)(0,(e,0))` has derivative `<score, DE e>` along the reference flow (thermal data). -/
theorem thd_g_hasDeriv (hf : ThermalData γ T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (z : Phase) (e : Pos) :
    HasDerivAt (fun u : ℝ => fderiv ℝ (ChaosF.Proofs.flhL f) (u, φ u 0 z) (0, (e, 0)))
      (inner ℝ (score f s (φ s 0 z)) (fderiv ℝ (E f s) (φ s 0 z).1 e)) s := by
  have h0 : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  have hγ : HasDerivAt (fun u : ℝ => (u, φ u 0 z)) ((1:ℝ), ((φ s 0 z).2, E f s (φ s 0 z).1)) s :=
    (hasDerivAt_id' s).prodMk (hφ.deriv 0 h0 s hs z)
  have hp : (s, φ s 0 z) ∈ ChaosF.Proofs.flhW T pad := ChaosF.Proofs.flhW_mk hs _
  have hD : HasDerivAt (fun u : ℝ => fderiv ℝ (ChaosF.Proofs.flhL f) (u, φ u 0 z))
      (fderiv ℝ (fderiv ℝ (ChaosF.Proofs.flhL f)) (s, φ s 0 z) ((1:ℝ), ((φ s 0 z).2, E f s (φ s 0 z).1))) s :=
    (thd_flh_D_hasFDeriv hf hp).comp_hasDerivAt s hγ
  have hA := hD.clm_apply (hasDerivAt_const s ((0:ℝ), (e, (0:Pos))))
  have hL3 := thd_flh_L3 hf hp (1, ((φ s 0 z).2, E f s (φ s 0 z).1)) (0, (e, 0))
  have hL2 := thd_flh_L2 hf hp (e, 0)
  dsimp only at hL2
  have hv := thd_flh_v hf hp (fderiv ℝ (E f s) (φ s 0 z).1 e)
  dsimp only at hv
  convert hA using 1
  simp only [map_zero, add_zero]
  rw [hL3, eq_neg_of_add_eq_zero_left hL2, hv, neg_neg]

/-! ## Symmetry of the derivative of the field: `E = -grad pot` with `pot` of class `C^2` -/

/-- The derivative of the field is symmetric: `<DE a, b> = <DE b, a>` (`E = -grad U`, `U = pot`). -/
theorem thd_DE_symm (hf : ThermalData γ T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (x : Pos)
    (a b : Pos) :
    inner ℝ (fderiv ℝ (E f t) x a) b = inner ℝ (fderiv ℝ (E f t) x b) a := by
  have hEc : ContDiff ℝ 2 (E f t) := thd_E_c2 hf.toDensData ht
  -- the gradient of the potential
  have hgrad : ∀ y : Pos, fderiv ℝ (pot f t) y = (InnerProductSpace.toDual ℝ Pos) (-(E f t y)) := by
    intro y
    exact (thd_pot_grad hf ht y).hasFDerivAt.fderiv
  have hfun : fderiv ℝ (pot f t) = fun y : Pos => (InnerProductSpace.toDual ℝ Pos) (-(E f t y)) :=
    funext hgrad
  have hdual : ContDiff ℝ 1 (fun y : Pos => (InnerProductSpace.toDual ℝ Pos) (-(E f t y))) :=
    (InnerProductSpace.toDual ℝ Pos).contDiff.comp (hEc.neg.of_le (by norm_num))
  have hpot : ContDiff ℝ 2 (pot f t) := by
    apply (contDiff_succ_iff_fderiv (n := 1)).2
    refine ⟨?_, ?_, ?_⟩
    · intro y
      exact (thd_pot_grad hf ht y).differentiableAt
    · intro h; simp at h
    · rw [hfun]; exact hdual
  have hsymm := (hpot.contDiffAt (x := x)).isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
    a b
  -- the second derivative in terms of `DE`
  have hd2 : ∀ u v : Pos, fderiv ℝ (fderiv ℝ (pot f t)) x u v = -inner ℝ (fderiv ℝ (E f t) x u) v := by
    intro u v
    rw [hfun]
    have hE1 : HasFDerivAt (fun y : Pos => -(E f t y)) (-(fderiv ℝ (E f t) x)) x :=
      ((hEc.differentiable (by norm_num) x).hasFDerivAt).neg
    have hT : HasFDerivAt (fun y : Pos => (InnerProductSpace.toDual ℝ Pos) (-(E f t y)))
        ((InnerProductSpace.toDual ℝ Pos).toContinuousLinearMap.comp (-(fderiv ℝ (E f t) x))) x :=
      (InnerProductSpace.toDual ℝ Pos).toContinuousLinearMap.hasFDerivAt.comp x hE1
    rw [hT.fderiv]
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hd2, hd2] at hsymm
  have := congrArg Neg.neg hsymm
  simpa using this

end ChaosF.Thd
