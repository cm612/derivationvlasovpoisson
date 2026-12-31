module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxtA

/-! # Part 2a: definitions and gradient calculus for the Taylor formula

The remainder `R_s = log f_s - log f_0 - s V_0 log f_0`, the first-order coefficient
`c = -∇ log ρ₀ + β E_0`, and the identity `∇_v log f_s = -β v + s c(x) + ∇_v R_s`, which is
exact (no analytic input is used here beyond the smoothness of `c`). -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal ContDiff

namespace RieszChaos

namespace ProofsB.Mxw

/-- The velocity gradient at `z = (x, v)` of `g`, with `x` frozen. -/
noncomputable def mxtGradV (g : Phase → ℝ) (z : Phase) : Pos :=
  gradient (fun w : Pos => g (position z, w)) (velocity z)

/-- The Vlasov generator `V_s g = -(v, E_s(x)) · ∇g` (TeX 2180–2183). -/
noncomputable def mxtGen (f : ℝ → Phase → ℝ) (s : ℝ) (g : Phase → ℝ) (z : Phase) : ℝ :=
  -(fderiv ℝ g z (vlasovField 2 f s z))

/-- The remainder `R_s = log f_s - log f_0 - s V_0 log f_0`. -/
noncomputable def mxtRem (f : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ :=
  Real.log (f s z) - Real.log (f 0 z) - s * mxtGen f 0 (fun w => Real.log (f 0 w)) z

/-- The first-order coefficient `c = -∇ log ρ₀ + β E_0` (TeX 2185). -/
noncomputable def mxtC (ρ₀ : Pos → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (x : Pos) : Pos :=
  -gradient (fun y : Pos => Real.log (ρ₀ y)) x + β • rieszField 2 f 0 x

/-- The linear map `D ↦ ∇_v`: the Riesz representative of `D` restricted to velocities. -/
noncomputable def mxtLam : (Phase →L[ℝ] ℝ) →L[ℝ] Pos :=
  (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ Pos Phase ℝ).flip (ContinuousLinearMap.inr ℝ Pos Pos))

/-- The velocity gradient is `mxtLam` applied to the phase derivative. -/
theorem mxtGradV_eq_lam {g : Phase → ℝ} (hg : Differentiable ℝ g) (z : Phase) :
    mxtGradV g z = mxtLam (fderiv ℝ g z) := by
  have hcomp : HasFDerivAt (fun w : Pos => g (position z, w))
      ((fderiv ℝ g (position z, velocity z)).comp (ContinuousLinearMap.inr ℝ Pos Pos))
      (velocity z) :=
    (hg (position z, velocity z)).hasFDerivAt.comp (velocity z)
      (hasFDerivAt_prodMk_right (position z) (velocity z))
  unfold mxtGradV gradient
  rw [hcomp.fderiv]
  rfl

/-- Derivatives of the velocity gradient are controlled by one more phase derivative. -/
theorem mxtGradV_iteratedFDeriv_le {g : Phase → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (n : ℕ)
    (z : Phase) :
    ‖iteratedFDeriv ℝ n (fun w => mxtGradV g w) z‖ ≤
      ‖mxtLam‖ * ‖iteratedFDeriv ℝ (n + 1) g z‖ := by
  have hfun : (fun w => mxtGradV g w) = mxtLam ∘ fderiv ℝ g := by
    funext w
    exact mxtGradV_eq_lam (hg.differentiable (by simp)) w
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right (by simp)
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_left mxtLam (hd.contDiffAt (x := z))
    (i := n) (by simp)]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_fderiv]

/-- A function with a given Fréchet derivative `toDual ξ` at `x` has gradient `ξ`. -/
theorem mxt_gradient_eq_of_fderiv {g : Pos → ℝ} {x ξ : Pos}
    (h : fderiv ℝ g x = (InnerProductSpace.toDual ℝ Pos) ξ) : gradient g x = ξ := by
  unfold gradient
  rw [h, LinearIsometryEquiv.symm_apply_apply]

/-- The derivative of `y ↦ log ρ₀ y` is the inner product with its gradient. -/
theorem mxt_fderiv_apply_eq_inner {ρ₀ : Pos → ℝ} (x v : Pos) :
    fderiv ℝ (fun y : Pos => Real.log (ρ₀ y)) x v = ⟪gradient (fun y : Pos => Real.log (ρ₀ y)) x, v⟫_ℝ := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

/-- The gradient of `w ↦ C - (β/2) ‖w‖²` is `-β w`. -/
theorem mxt_hasFDerivAt_quad (C β : ℝ) (w : Pos) :
    HasFDerivAt (fun w' : Pos => C - β / 2 * ‖w'‖ ^ 2)
      ((InnerProductSpace.toDual ℝ Pos) (-(β • w))) w := by
  have h := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (β / 2)).const_sub C
  convert h using 1
  ext u
  simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  ring

/-- The closed form of the time-zero log density (TeX 2187–2190, `f_0 = ρ₀ × Maxwellian`). -/
theorem mxt_log_f0 {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (z : Phase) :
    Real.log (f 0 z) = Real.log (ρ₀ z.1) + Real.log ((β / (2 * Real.pi)) ^ (3 / 2 : ℝ)) -
      β / 2 * ‖z.2‖ ^ 2 := by
  obtain ⟨x, v⟩ := z
  have hc : 0 < (β / (2 * Real.pi)) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos h.hβ (mul_pos two_pos Real.pi_pos)) _
  dsimp only
  rw [h.initial x v, Real.log_mul (mul_pos (h.density_pos x) hc).ne' (Real.exp_pos _).ne',
    Real.log_mul (h.density_pos x).ne' hc.ne', Real.log_exp]
  ring

/-- The partial derivative of the closed form of `log f_0` in the phase variable. -/
theorem mxt_fderiv_closed {ρ₀ : Pos → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ₀) (hpos : ∀ y, 0 < ρ₀ y)
    (β K : ℝ) (z : Phase) (a b : Pos) :
    fderiv ℝ (fun w : Phase => Real.log (ρ₀ w.1) + K - β / 2 * ‖w.2‖ ^ 2) z (a, b) =
      fderiv ℝ (fun y : Pos => Real.log (ρ₀ y)) z.1 a - β * ⟪z.2, b⟫_ℝ := by
  have hLx : DifferentiableAt ℝ (fun y : Pos => Real.log (ρ₀ y)) z.1 :=
    ((hρ.log (fun y => (hpos y).ne')).differentiable (by simp)) _
  have h1 : HasFDerivAt (fun w : Phase => Real.log (ρ₀ w.1))
      ((fderiv ℝ (fun y : Pos => Real.log (ρ₀ y)) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)) z :=
    hLx.hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : Phase => ‖w.2‖ ^ 2)
      (((2 : ℕ) • innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos)) z :=
    (hasStrictFDerivAt_norm_sq z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have h3 : HasFDerivAt (fun w : Phase => Real.log (ρ₀ w.1) + K - β / 2 * ‖w.2‖ ^ 2)
      ((fderiv ℝ (fun y : Pos => Real.log (ρ₀ y)) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos) -
        (β / 2) • (((2 : ℕ) • innerSL ℝ z.2).comp (ContinuousLinearMap.snd ℝ Pos Pos))) z :=
    (h1.add_const K).sub (h2.const_mul (β / 2))
  rw [h3.fderiv]
  simp [innerSL_apply_apply]
  ring


/-- The generator of `log f_0` is the pairing of `c(x)` with the velocity. -/
theorem mxt_gen0_eq {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (z : Phase) :
    mxtGen f 0 (fun w => Real.log (f 0 w)) z = ⟪mxtC ρ₀ β f z.1, z.2⟫_ℝ := by
  have hfun : (fun w => Real.log (f 0 w)) = fun w : Phase =>
      Real.log (ρ₀ w.1) + Real.log ((β / (2 * Real.pi)) ^ (3 / 2 : ℝ)) - β / 2 * ‖w.2‖ ^ 2 :=
    funext (mxt_log_f0 h)
  unfold mxtGen
  rw [hfun]
  have hv : vlasovField 2 f 0 z = (z.2, rieszField 2 f 0 z.1) := rfl
  rw [hv, mxt_fderiv_closed (mxt_rho_contDiff h) h.density_pos, mxt_fderiv_apply_eq_inner]
  unfold mxtC
  simp only [inner_add_left, inner_neg_left, real_inner_smul_left]
  rw [real_inner_comm z.2 (rieszField 2 f 0 z.1)]
  ring

/-- The velocity gradient of the time-zero log density is `-β v`. -/
theorem mxt_gradV_L0 {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (z : Phase) :
    mxtGradV (fun w => Real.log (f 0 w)) z = -(β • velocity z) := by
  unfold mxtGradV
  apply mxt_gradient_eq_of_fderiv
  have hfun : (fun w : Pos => Real.log (f 0 (position z, w))) = fun w : Pos =>
      (Real.log (ρ₀ (position z)) + Real.log ((β / (2 * Real.pi)) ^ (3 / 2 : ℝ))) -
        β / 2 * ‖w‖ ^ 2 :=
    funext fun w => mxt_log_f0 h (position z, w)
  rw [hfun]
  exact (mxt_hasFDerivAt_quad _ β (velocity z)).fderiv

/-- The velocity gradient of the generator term is `c(x)`. -/
theorem mxt_gradV_gen0 {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (z : Phase) :
    mxtGradV (fun w => mxtGen f 0 (fun u => Real.log (f 0 u)) w) z = mxtC ρ₀ β f z.1 := by
  unfold mxtGradV
  apply mxt_gradient_eq_of_fderiv
  have hfun : (fun w : Pos => mxtGen f 0 (fun u => Real.log (f 0 u)) (position z, w)) =
      fun w : Pos => ⟪mxtC ρ₀ β f (position z), w⟫_ℝ :=
    funext fun w => mxt_gen0_eq h (position z, w)
  rw [hfun]
  have hL : (fun w : Pos => ⟪mxtC ρ₀ β f (position z), w⟫_ℝ) =
      ⇑(innerSL ℝ (mxtC ρ₀ β f (position z))) := by
    funext w
    rw [innerSL_apply_apply]
  rw [hL, ContinuousLinearMap.fderiv]
  ext u
  simp only [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  rfl

/-- The velocity gradient is linear in the phase function, for differentiable functions. -/
theorem mxt_gradV_sub {A B G : Phase → ℝ} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (hG : Differentiable ℝ G) (s : ℝ) (z : Phase) :
    mxtGradV (fun w => A w - B w - s * G w) z =
      mxtGradV A z - mxtGradV B z - s • mxtGradV G z := by
  have hd : Differentiable ℝ (fun w => A w - B w - s * G w) :=
    (hA.sub hB).sub (hG.const_mul s)
  have hF : HasFDerivAt (fun w => A w - B w - s * G w)
      (fderiv ℝ A z - fderiv ℝ B z - s • fderiv ℝ G z) z :=
    ((hA z).hasFDerivAt.sub (hB z).hasFDerivAt).sub ((hG z).hasFDerivAt.const_mul s)
  rw [mxtGradV_eq_lam hd, mxtGradV_eq_lam hA, mxtGradV_eq_lam hB, mxtGradV_eq_lam hG, hF.fderiv,
    map_sub, map_sub, map_smul]

/-- The exact first-order identity `∇_v log f_s = -β v + s c(x) + ∇_v R_s` (TeX 2176–2181). -/
theorem mxt_grad_log_identity {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) (hc : Differentiable ℝ (mxtC ρ₀ β f)) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (z : Phase) :
    mxtGradV (fun w => Real.log (f s w)) z =
      -(β • velocity z) + s • mxtC ρ₀ β f z.1 + mxtGradV (mxtRem f s) z := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  have hA : Differentiable ℝ (fun w => Real.log (f s w)) :=
    ((h.schwartz.contDiff s hs).log (fun w => (mxt_positive h s hs w).ne')).differentiable
      (by simp)
  have hB : Differentiable ℝ (fun w => Real.log (f 0 w)) :=
    ((h.schwartz.contDiff 0 h0).log (fun w => (mxt_positive h 0 h0 w).ne')).differentiable
      (by simp)
  have hG : Differentiable ℝ (fun w : Phase => mxtGen f 0 (fun u => Real.log (f 0 u)) w) := by
    have hfun : (fun w : Phase => mxtGen f 0 (fun u => Real.log (f 0 u)) w) =
        fun w => ⟪mxtC ρ₀ β f w.1, w.2⟫_ℝ :=
      funext fun w => mxt_gen0_eq h w
    rw [hfun]
    exact (hc.comp differentiable_fst).inner ℝ differentiable_snd
  have e : mxtRem f s = fun w => Real.log (f s w) - Real.log (f 0 w) -
      s * mxtGen f 0 (fun u => Real.log (f 0 u)) w := rfl
  rw [e, mxt_gradV_sub hA hB hG s z, mxt_gradV_L0 h z, mxt_gradV_gen0 h z]
  abel

end ProofsB.Mxw

end RieszChaos
