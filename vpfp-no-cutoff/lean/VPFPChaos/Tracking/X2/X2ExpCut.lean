module

public import VPFPChaos.Tracking.X2.X2EnergyCut
public import VPFPChaos.Infra.Dynkin.Taylor
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# X2: exponential localisation cuts and the `genK` chain rule

Given a smooth compactly supported `g`, the function `exp (lam * g)` is `IsC3b`
(its difference from `1` is compactly supported and smooth).  We also prove
the exact chain rule for the Dynkin generator on `exp (lam * g)`:

`genK σ (exp (lam * g)) z β = exp (lam * g z) *
  (lam * genK σ g z β + σ * lam ^ 2 * ∑ i, ‖∂_{v_i} g z‖ ^ 2)`.

The Laplacian composition rule is copied from Part C's
`VPFPChaos/Occupation/GeneratorBound.lean` (`occ_laplacian_comp`) so that this
module only depends on built modules.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos.Tracking.Interface CoulombCutoff MeasureTheory Set Classical Filter Topology
open InnerProductSpace
open scoped NNReal ENNReal

/-! ### Exponential cut is `C^∞` with compactly supported difference from `1` -/

/-- The exponential cut `z ↦ exp (lam * g z)`. -/
noncomputable def trkX2_expCut {N : ℕ} (g : Config N → ℝ) (lam : ℝ) (z : Config N) : ℝ :=
  Real.exp (lam * g z)

/-- `exp (lam * g)` is smooth when `g` is. -/
lemma trkX2_expCut_contDiff {N : ℕ} {g : Config N → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (lam : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (trkX2_expCut g lam) := by
  unfold trkX2_expCut
  exact Real.contDiff_exp.comp (contDiff_const.mul hg)

/-- The difference `exp (lam * g) - 1` has compact support when `g` does. -/
lemma trkX2_expCut_sub_one_hasCompactSupport {N : ℕ} {g : Config N → ℝ}
    (hcs : HasCompactSupport g) (lam : ℝ) :
    HasCompactSupport (fun z : Config N => trkX2_expCut g lam z - 1) := by
  refine hcs.comp_left (g := fun t : ℝ => Real.exp (lam * t) - 1) ?_
  simp

/-- `exp (lam * g)` is `IsC3b` when `g` is smooth and compactly supported. -/
theorem trkX2_expCut_isC3b {N : ℕ} {g : Config N → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hcs : HasCompactSupport g) (lam : ℝ) :
    ∃ K, VPFPChaos.Dynkin.IsC3b (trkX2_expCut g lam) K := by
  let h : Config N → ℝ := fun z => trkX2_expCut g lam z - 1
  have hh : ContDiff ℝ (⊤ : ℕ∞) h :=
    (trkX2_expCut_contDiff hg lam).sub contDiff_const
  have hhcs : HasCompactSupport h := trkX2_expCut_sub_one_hasCompactSupport hcs lam
  obtain ⟨K, hK⟩ := trkX2_isC3b_of_compactSupport hh hhcs
  have hK0 : 0 ≤ K := le_trans (abs_nonneg (h 0)) (hK.bound0 0)
  refine ⟨K + 1, ?_, ?_, ?_, ?_, ?_⟩
  · -- `h + 1 = trkX2_expCut g lam`
    have heq : trkX2_expCut g lam = fun z => h z + 1 := by
      funext z; dsimp [h]; ring
    rw [heq]
    exact hK.contDiff.add contDiff_const
  · intro z
    have hval : trkX2_expCut g lam z = h z + 1 := by dsimp [h, trkX2_expCut]; ring
    rw [hval]
    have htri : |h z + 1| ≤ |h z| + 1 := by
      simpa using abs_add_le (h z) (1 : ℝ)
    linarith [hK.bound0 z]
  · intro z
    have heq : trkX2_expCut g lam = fun z : Config N => h z + 1 := by
      funext w; dsimp [h]; ring
    rw [heq, fderiv_add_const (c := (1 : ℝ))]
    linarith [hK.bound1 z]
  · intro z
    have heq : trkX2_expCut g lam = fun z : Config N => h z + 1 := by
      funext w; dsimp [h]; ring
    rw [heq, iteratedFDeriv_add_const (𝕜 := ℝ) (by norm_num : (1 : ℕ) ≤ 2) (f := h) (c := (1 : ℝ))]
    linarith [hK.bound2 z]
  · intro z
    have heq : trkX2_expCut g lam = fun z : Config N => h z + 1 := by
      funext w; dsimp [h]; ring
    rw [heq, iteratedFDeriv_add_const (𝕜 := ℝ) (by norm_num : (1 : ℕ) ≤ 3) (f := h) (c := (1 : ℝ))]
    linarith [hK.bound3 z]

/-! ### Gradient and Laplacian chain rules -/

/-- Gradient of `exp (lam * h)` on `Pos`. -/
lemma trkX2_gradient_exp_pos {h : Pos → ℝ} {x : Pos} (hh : DifferentiableAt ℝ h x)
    (lam : ℝ) :
    gradient (fun y : Pos => Real.exp (lam * h y)) x =
      (Real.exp (lam * h x) * lam) • gradient h x := by
  have hfd : HasFDerivAt (fun y : Pos => Real.exp (lam * h y))
      (Real.exp (lam * h x) • (lam • fderiv ℝ h x)) x := by
    have h1 : HasFDerivAt (fun y : Pos => lam * h y) (lam • fderiv ℝ h x) x :=
      hh.hasFDerivAt.const_mul lam
    exact h1.exp
  refine ext_inner_left ℝ fun c => ?_
  rw [trkX2_inner_gradient_eq, hfd.fderiv]
  change Real.exp (lam * h x) * (lam * fderiv ℝ h x c) =
    inner ℝ c ((Real.exp (lam * h x) * lam) • gradient h x)
  rw [real_inner_smul_right, trkX2_inner_gradient_eq]
  ring

/-- Evaluation at a fixed direction commutes with differentiating a
continuous-linear-map-valued function. -/
private lemma trkX2_eval_fderiv {F : Pos → Pos →L[ℝ] ℝ} {x : Pos}
    (hF : DifferentiableAt ℝ F x) (e : Pos) :
    fderiv ℝ (fun y => F y e) x = (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ F x) :=
  ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hF.hasFDerivAt).fderiv

/-- Diagonal second derivative for composition with a real scalar map. -/
private lemma trkX2_second_comp_diag {f : Pos → ℝ} {g : ℝ → ℝ} {x : Pos}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) (e : Pos) :
    fderiv ℝ (fderiv ℝ (fun y => g (f y))) x e e =
      deriv g (f x) * fderiv ℝ (fderiv ℝ f) x e e +
      deriv (deriv g) (f x) * (fderiv ℝ f x e)^2 := by
  have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg' : DifferentiableAt ℝ (deriv g) (f x) :=
    (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hgf : ContDiffAt ℝ 2 (fun y => g (f y)) x := hg.comp x hf
  have hgf' : DifferentiableAt ℝ (fderiv ℝ (fun y => g (f y))) x :=
    (hgf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let F := fun y => fderiv ℝ f y e
  let G := fun y => deriv g (f y)
  have hFd : HasFDerivAt F ((ContinuousLinearMap.apply ℝ ℝ e).comp
      (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp x hf'.hasFDerivAt
  have hGd : HasFDerivAt G (deriv (deriv g) (f x) • fderiv ℝ f x) x :=
    hg'.hasDerivAt.comp_hasFDerivAt x hfd.hasFDerivAt
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 g (f y) :=
    hfd.continuousAt.eventually (hg.eventually (by simp))
  have hloc : (fun y => fderiv ℝ (fun v => g (f v)) y e) =ᶠ[𝓝 x]
      (fun y => G y * F y) := by
    filter_upwards [hf.eventually (by simp), hev] with y hfy hgy
    have hm : HasFDerivAt (fun v => g (f v))
        (deriv g (f y) • fderiv ℝ f y) y :=
      (hgy.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt y
        (hfy.differentiableAt (by norm_num)).hasFDerivAt
    rw [hm.fderiv]
    rfl
  have hle := congrArg (fun L : Pos →L[ℝ] ℝ => L e)
    ((trkX2_eval_fderiv hgf' e).symm.trans (hloc.fderiv_eq.trans (hGd.mul hFd).fderiv))
  change fderiv ℝ (fderiv ℝ (fun y => g (f y))) x e e =
    deriv g (f x) * fderiv ℝ (fderiv ℝ f) x e e +
      fderiv ℝ f x e * (deriv (deriv g) (f x) * fderiv ℝ f x e) at hle
  rw [hle]
  ring

/-- Scalar chain rule for the Euclidean Laplacian. -/
private lemma trkX2_laplacian_comp {f : Pos → ℝ} {g : ℝ → ℝ} {x : Pos}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g (f x)) :
    Laplacian.laplacian (fun y => g (f y)) x =
      deriv g (f x) * Laplacian.laplacian f x +
        deriv (deriv g) (f x) * ‖gradient f x‖ ^ 2 := by
  let e := stdOrthonormalBasis ℝ Pos
  have he (p : Pos → ℝ) : Laplacian.laplacian p x =
      ∑ i, fderiv ℝ (fderiv ℝ p) x (e i) (e i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, e]
  rw [he, he]
  simp_rw [trkX2_second_comp_diag hf hg, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  rw [← e.sum_sq_norm_inner_left (gradient f x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hf.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt.fderiv]
  simp [InnerProductSpace.toDual, Real.norm_eq_abs, sq_abs]

/-- Laplacian chain rule for `exp (lam * h)`. -/
lemma trkX2_laplacian_exp_mul {h : Pos → ℝ} {x : Pos} (hh : ContDiffAt ℝ 2 h x)
    (lam : ℝ) :
    Laplacian.laplacian (fun y : Pos => Real.exp (lam * h y)) x =
      Real.exp (lam * h x) *
        (lam * Laplacian.laplacian h x + lam ^ 2 * ‖gradient h x‖ ^ 2) := by
  have hg : ContDiffAt ℝ 2 (fun s : ℝ => Real.exp (lam * s)) (h x) :=
    Real.contDiff_exp.contDiffAt.comp (h x) (contDiffAt_id.const_smul lam)
  have h1 : deriv (fun s : ℝ => Real.exp (lam * s)) (h x) =
      lam * Real.exp (lam * h x) := by
    have hd : HasDerivAt (fun s : ℝ => Real.exp (lam * s))
        (Real.exp (lam * h x) * lam) (h x) := by
      have := ((hasDerivAt_id (h x)).const_mul lam).exp
      simpa only [id_eq, mul_one] using this
    rw [hd.deriv]
    ring
  have h2 : deriv (deriv (fun s : ℝ => Real.exp (lam * s))) (h x) =
      lam ^ 2 * Real.exp (lam * h x) := by
    have hfun : deriv (fun s : ℝ => Real.exp (lam * s)) =
        fun s : ℝ => lam * Real.exp (lam * s) := by
      funext s
      have hd : HasDerivAt (fun t : ℝ => Real.exp (lam * t))
          (Real.exp (lam * s) * lam) s := by
        have := ((hasDerivAt_id s).const_mul lam).exp
        simpa only [id_eq, mul_one] using this
      rw [hd.deriv]
      ring
    rw [hfun]
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (lam * t))
        (Real.exp (lam * h x) * lam) (h x) := by
      have := ((hasDerivAt_id (h x)).const_mul lam).exp
      simpa only [id_eq, mul_one] using this
    have hd2 : HasDerivAt (fun s : ℝ => lam * Real.exp (lam * s))
        (lam * (Real.exp (lam * h x) * lam)) (h x) :=
      hexp.const_mul lam
    rw [hd2.deriv]
    ring
  rw [trkX2_laplacian_comp hh hg, h1, h2]
  ring

end VPFPChaos.Tracking.X2
