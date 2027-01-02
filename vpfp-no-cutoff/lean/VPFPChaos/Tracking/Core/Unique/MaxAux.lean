module

public import VPFPChaos.Tracking.Core.Kolm.Defs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Second-order test at a local maximum, for the velocity Laplacian

* `trkCU_deriv_deriv_nonpos`: a one-variable function with a local maximum at `0` has
  `deriv (deriv h) 0 ≤ 0`.
* `trkCU_iteratedFDeriv_line`: along the line `τ ↦ v + τ e`, the second derivative is the
  second Fréchet derivative on the direction `e`.
* `trkCU_laplacian_nonpos`: a `C²` function on `Pos` with a local maximum at `v` has
  nonpositive Laplacian at `v`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set
open scoped Topology

/-- A one-variable function with a local maximum at `0` has nonpositive second derivative. -/
theorem trkCU_deriv_deriv_nonpos {h : ℝ → ℝ} (hc : ContinuousAt h 0) (hmax : IsLocalMax h 0) :
    deriv (deriv h) 0 ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  have hd : deriv h 0 = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin h 0 := isLocalMin_of_deriv_deriv_pos hpos hd hc
  have hmax' : ∀ᶠ y in nhds (0 : ℝ), h y ≤ h 0 := hmax
  have hmin' : ∀ᶠ y in nhds (0 : ℝ), h 0 ≤ h y := hmin
  have hev : h =ᶠ[nhds 0] fun _ => h 0 := by
    filter_upwards [hmax', hmin'] with y h1 h2
    exact le_antisymm h1 h2
  have h3 : deriv (deriv h) 0 = 0 := by
    rw [hev.deriv.deriv_eq]
    simp
  linarith

/-- Along the line `τ ↦ v + τ • e`, the second derivative at `0` is the second derivative
of `g` at `v` on the pair `(e, e)`. -/
theorem trkCU_iteratedFDeriv_line {g : Pos → ℝ} (hg : ContDiff ℝ 2 g) (v e : Pos) :
    iteratedFDeriv ℝ 2 g v ![e, e] = deriv (deriv (fun τ : ℝ => g (v + τ • e))) 0 := by
  set L : ℝ →L[ℝ] Pos := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e with hL
  have hLapp : ∀ τ : ℝ, L τ = τ • e := fun τ => by simp [hL]
  set G : Pos → ℝ := fun y => g (v + y) with hG
  have hGd : ContDiff ℝ 2 G := hg.comp (contDiff_const.add contDiff_id)
  have hfun : (fun τ : ℝ => g (v + τ • e)) = G ∘ L := by
    funext τ
    simp [hG, hLapp]
  have hG0 : iteratedFDeriv ℝ 2 G 0 = iteratedFDeriv ℝ 2 g v := by
    have := iteratedFDeriv_comp_add_left (𝕜 := ℝ) 2 v (0 : Pos) (f := g)
    simpa [hG] using this
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right L hGd (0 : ℝ) (i := 2)
    (by norm_num)
  have hd2 : deriv (deriv (fun τ : ℝ => g (v + τ • e))) 0
      = iteratedFDeriv ℝ 2 (fun τ : ℝ => g (v + τ • e)) 0 (fun _ => 1) := by
    rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_succ, iteratedDeriv_one]
  have hL0 : L 0 = 0 := by simp [hLapp]
  rw [hd2, hfun, hcomp, hL0, hG0]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hLapp, one_smul]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The Laplacian of a `C²` function at a local maximum is nonpositive. -/
theorem trkCU_laplacian_nonpos {g : Pos → ℝ} (hg : ContDiff ℝ 2 g) {v : Pos}
    (hmax : IsLocalMax g v) : Laplacian.laplacian g v ≤ 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  dsimp only
  have hline : ∀ e : Pos, IsLocalMax (fun τ : ℝ => g (v + τ • e)) 0 := by
    intro e
    have hm : IsLocalMax g (v + (0 : ℝ) • e) := by simpa using hmax
    exact IsLocalMax.comp_continuous (f := g) (g := fun τ : ℝ => v + τ • e) (b := 0) hm
      (by fun_prop)
  have hcont : ∀ e : Pos, ContinuousAt (fun τ : ℝ => g (v + τ • e)) 0 := by
    intro e
    exact (hg.continuous.comp (by fun_prop)).continuousAt
  apply Finset.sum_nonpos
  intro i _
  rw [trkCU_iteratedFDeriv_line hg v]
  exact trkCU_deriv_deriv_nonpos (hcont _) (hline _)

end VPFPChaos.Tracking.Core
