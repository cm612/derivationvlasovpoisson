module

public import RieszChaos.ProofsB.ProductReplacementV3
public import RieszChaos.ProofsB.QuadraticFormGaussian
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# Quadratic-form Taylor expansion and smooth majorants

For `f(x) = ψ((q_B(x) - c) / δ)` with a symmetric matrix `B`, the first two
Taylor coefficients along `A + s z` are explicit and cancel between any two
measures with the same mean and covariance.  The third-order Taylor remainder
is bounded in terms of `ψ'''`, `ψ''` and the operator norm of `B`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped RealInnerProductSpace NNReal

namespace RieszChaos.PathLossMixture

noncomputable section

variable {l : ℕ}

/-- Symmetry of the bilinear form of a Hermitian matrix on Euclidean space. -/
lemma inner_toEuclideanCLM_selfAdjoint (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (x y : Euc l) :
    ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x, y⟫ =
      ⟪x, Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B y⟫ := by
  have hsymm : Matrix.transpose B = B := by
    ext i j
    simpa using hB.apply i j
  calc ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x, y⟫
      = ⟪y, Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x⟫ := real_inner_comm _ _
    _ = y.ofLp ⬝ᵥ (B *ᵥ x.ofLp) := Matrix.inner_toEuclideanCLM B y x
    _ = x.ofLp ⬝ᵥ (Matrix.transpose B *ᵥ y.ofLp) :=
        (Matrix.dotProduct_transpose_mulVec B x.ofLp y.ofLp).symm
    _ = x.ofLp ⬝ᵥ (B *ᵥ y.ofLp) := by rw [hsymm]
    _ = ⟪x, Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B y⟫ :=
        (Matrix.inner_toEuclideanCLM B x y).symm

/-- The quadratic form along an affine line. -/
lemma matQuad_line (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian)
    (A H : Euc l) (t : ℝ) :
    matQuad B (A + t • H) =
      matQuad B A + 2 * t * ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, H⟫ +
        t ^ 2 * matQuad B H := by
  have hBlin : Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B (A + t • H) =
      Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A +
        t • Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B H := by
    simp
  have hsymm := inner_toEuclideanCLM_selfAdjoint B hB A H
  have hHBA : ⟪H, Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A⟫ =
      ⟪A, Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B H⟫ := by
    rw [real_inner_comm, hsymm]
  simp only [matQuad, hBlin, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hsymm, hHBA]
  ring

/-- Kernel of the Taylor expansion: `f(x) = ψ ((q_B(x) - c)/δ)`. -/
def quadU (B : Matrix (Fin l) (Fin l) ℝ) (c δ : ℝ) (x : Euc l) : ℝ :=
  (matQuad B x - c) / δ

/-- First Taylor coefficient (unscaled direction `z`). -/
def quadEll (B : Matrix (Fin l) (Fin l) ℝ) (ψ : ℝ → ℝ) (c δ : ℝ)
    (A z : Euc l) : ℝ :=
  iteratedDeriv 1 ψ (quadU B c δ A) *
    (2 * ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, z⟫ / δ)

/-- Second Taylor coefficient (unscaled direction `z`, with the `1/2` included). -/
def quadQ (B : Matrix (Fin l) (Fin l) ℝ) (ψ : ℝ → ℝ) (c δ : ℝ)
    (A z : Euc l) : ℝ :=
  (1 / 2 : ℝ) * iteratedDeriv 2 ψ (quadU B c δ A) *
      (2 * ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, z⟫ / δ) ^ 2 +
    iteratedDeriv 1 ψ (quadU B c δ A) * (matQuad B z / δ)

lemma hasDerivAt_poly2_linear (a1 a2 t : ℝ) :
    HasDerivAt (fun s : ℝ => a1 + 2 * a2 * s) (2 * a2) t := by
  have h := (hasDerivAt_const t a1).add ((hasDerivAt_id t).const_mul (2 * a2))
  have hfun : ((fun _ : ℝ => a1) + fun s : ℝ => 2 * a2 * id s) =
      fun s : ℝ => a1 + 2 * a2 * s := by
    funext s; simp
  rw [hfun] at h
  have hval : (0 : ℝ) + 2 * a2 * 1 = 2 * a2 := by ring
  rw [hval] at h
  exact h

lemma hasDerivAt_poly2 (a0 a1 a2 t : ℝ) :
    HasDerivAt (fun s : ℝ => a0 + a1 * s + a2 * s ^ 2) (a1 + 2 * a2 * t) t := by
  have h1 := (hasDerivAt_const t a0).add ((hasDerivAt_id t).const_mul a1)
  have hfun1 : ((fun _ : ℝ => a0) + fun s : ℝ => a1 * id s) =
      fun s : ℝ => a0 + a1 * s := by funext s; simp
  rw [hfun1] at h1
  have hval1 : (0 : ℝ) + a1 * 1 = a1 := by ring
  rw [hval1] at h1
  have h2 := (hasDerivAt_pow 2 t).const_mul a2
  have hval2 : a2 * ((2 : ℕ) * t ^ (2 - 1)) = 2 * a2 * t := by norm_num; ring
  rw [hval2] at h2
  have hsum := h1.add h2
  have hfun : ((fun s : ℝ => a0 + a1 * s) + fun s : ℝ => a2 * s ^ 2) =
      fun s : ℝ => a0 + a1 * s + a2 * s ^ 2 := by funext s; simp
  rw [hfun] at hsum
  exact hsum

lemma hasDerivAt_comp_poly2 {F : ℝ → ℝ} {a0 a1 a2 t : ℝ}
    (hF : DifferentiableAt ℝ F (a0 + a1 * t + a2 * t ^ 2)) :
    HasDerivAt (fun s : ℝ => F (a0 + a1 * s + a2 * s ^ 2))
      (deriv F (a0 + a1 * t + a2 * t ^ 2) * (a1 + 2 * a2 * t)) t :=
  hF.hasDerivAt.comp t (hasDerivAt_poly2 a0 a1 a2 t)

lemma hasDerivAt_iteratedDeriv_comp_poly2 {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (k : ℕ) (hk : k < 3) (a0 a1 a2 t : ℝ) :
    HasDerivAt (fun s : ℝ => iteratedDeriv k ψ (a0 + a1 * s + a2 * s ^ 2))
      (iteratedDeriv (k + 1) ψ (a0 + a1 * t + a2 * t ^ 2) * (a1 + 2 * a2 * t)) t := by
  have hdk : Differentiable ℝ (iteratedDeriv k ψ) :=
    hψ.differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hF : DifferentiableAt ℝ (iteratedDeriv k ψ) (a0 + a1 * t + a2 * t ^ 2) :=
    hdk _
  have h := hasDerivAt_comp_poly2 (F := iteratedDeriv k ψ) hF
  have hder : deriv (iteratedDeriv k ψ) (a0 + a1 * t + a2 * t ^ 2) =
      iteratedDeriv (k + 1) ψ (a0 + a1 * t + a2 * t ^ 2) := by
    rw [← iteratedDeriv_succ (n := k) (f := ψ)]
  rwa [hder] at h

/-- The three first derivatives of `t ↦ ψ(a0 + a1 t + a2 t²)`. -/
lemma derivatives_comp_poly2 {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (a0 a1 a2 t : ℝ) :
    let u : ℝ → ℝ := fun s => a0 + a1 * s + a2 * s ^ 2
    let g : ℝ → ℝ := fun s => ψ (u s)
    let g1 : ℝ → ℝ := fun s => iteratedDeriv 1 ψ (u s) * (a1 + 2 * a2 * s)
    let g2 : ℝ → ℝ := fun s => iteratedDeriv 2 ψ (u s) * (a1 + 2 * a2 * s) ^ 2 +
      2 * a2 * iteratedDeriv 1 ψ (u s)
    let g3 : ℝ → ℝ := fun s => iteratedDeriv 3 ψ (u s) * (a1 + 2 * a2 * s) ^ 3 +
      6 * a2 * (a1 + 2 * a2 * s) * iteratedDeriv 2 ψ (u s)
    HasDerivAt g (g1 t) t ∧ HasDerivAt g1 (g2 t) t ∧ HasDerivAt g2 (g3 t) t := by
  intro u g g1 g2 g3
  have h1 : HasDerivAt g (g1 t) t := by
    have h := hasDerivAt_iteratedDeriv_comp_poly2 hψ 0 (by norm_num) a0 a1 a2 t
    have h0 : iteratedDeriv 0 ψ = ψ := iteratedDeriv_zero
    have h1' : iteratedDeriv 1 ψ = deriv ψ := iteratedDeriv_one
    simpa [g, g1, u, h0, h1'] using h
  refine ⟨h1, ?_, ?_⟩
  · -- derivative of g1
    have hA : HasDerivAt (fun s => iteratedDeriv 1 ψ (u s))
        (iteratedDeriv 2 ψ (u t) * (a1 + 2 * a2 * t)) t := by
      simpa [u] using hasDerivAt_iteratedDeriv_comp_poly2 hψ 1 (by norm_num) a0 a1 a2 t
    have hB : HasDerivAt (fun s : ℝ => a1 + 2 * a2 * s) (2 * a2) t :=
      hasDerivAt_poly2_linear a1 a2 t
    have hmul := hA.mul hB
    have hfun : ((fun s => iteratedDeriv 1 ψ (u s)) * (fun s : ℝ => a1 + 2 * a2 * s)) = g1 := by
      funext s; simp [Pi.mul_apply, g1, u]
    rw [hfun] at hmul
    have hval : (iteratedDeriv 2 ψ (u t) * (a1 + 2 * a2 * t)) * (a1 + 2 * a2 * t) +
        iteratedDeriv 1 ψ (u t) * (2 * a2) = g2 t := by
      simp [g2]
      ring
    rw [hval] at hmul
    exact hmul
  · -- derivative of g2
    have hA : HasDerivAt (fun s => iteratedDeriv 2 ψ (u s))
        (iteratedDeriv 3 ψ (u t) * (a1 + 2 * a2 * t)) t := by
      simpa [u] using hasDerivAt_iteratedDeriv_comp_poly2 hψ 2 (by norm_num) a0 a1 a2 t
    have hB : HasDerivAt (fun s : ℝ => (a1 + 2 * a2 * s) ^ 2)
        (2 * (a1 + 2 * a2 * t) * (2 * a2)) t := by
      have hlin := hasDerivAt_poly2_linear a1 a2 t
      have hpow := hlin.pow 2
      have hfun : ((fun s : ℝ => a1 + 2 * a2 * s) ^ 2) =
          fun s : ℝ => (a1 + 2 * a2 * s) ^ 2 := by funext s; simp [Pi.pow_apply]
      rw [hfun] at hpow
      convert hpow using 1
      norm_num
    have hC : HasDerivAt (fun s => iteratedDeriv 1 ψ (u s))
        (iteratedDeriv 2 ψ (u t) * (a1 + 2 * a2 * t)) t := by
      simpa [u] using hasDerivAt_iteratedDeriv_comp_poly2 hψ 1 (by norm_num) a0 a1 a2 t
    have hmul := hA.mul hB
    have hlast := hC.const_mul (2 * a2)
    have hsum := hmul.add hlast
    have hfun : ((fun s => iteratedDeriv 2 ψ (u s)) * (fun s => (a1 + 2 * a2 * s) ^ 2) +
        (fun s => 2 * a2 * iteratedDeriv 1 ψ (u s))) = g2 := by
      funext s; simp [Pi.add_apply, Pi.mul_apply, g2, u]
    rw [hfun] at hsum
    have hval : (iteratedDeriv 3 ψ (u t) * (a1 + 2 * a2 * t)) *
          (a1 + 2 * a2 * t) ^ 2 +
        iteratedDeriv 2 ψ (u t) * (2 * (a1 + 2 * a2 * t) * (2 * a2)) +
        2 * a2 * (iteratedDeriv 2 ψ (u t) * (a1 + 2 * a2 * t)) = g3 t := by
      simp [g3]
      ring
    rw [hval] at hsum
    exact hsum

/-- Taylor polynomial of order two at `0` evaluated at `1`. -/
lemma taylorWithinEval_two_zero_one (g : ℝ → ℝ) (hgsmooth : ContDiff ℝ 3 g) :
    taylorWithinEval g 2 (Set.Icc (0 : ℝ) 1) 0 1 =
      g 0 + iteratedDeriv 1 g 0 + (1 / 2 : ℝ) * iteratedDeriv 2 g 0 := by
  have hU : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hg1 : ContDiff ℝ (1 : ℕ) g := hgsmooth.of_le (by norm_num)
  have hg2 : ContDiff ℝ (2 : ℕ) g := hgsmooth.of_le (by norm_num)
  have hd1 : iteratedDerivWithin 1 g (Set.Icc (0 : ℝ) 1) 0 = iteratedDeriv 1 g 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hU hg1.contDiffAt h0
  have hd2 : iteratedDerivWithin 2 g (Set.Icc (0 : ℝ) 1) 0 = iteratedDeriv 2 g 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hU hg2.contDiffAt h0
  rw [show (2 : ℕ) = 1 + 1 by norm_num, taylorWithinEval_succ g 1,
    taylorWithinEval_succ g 0]
  simp only [Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
    Nat.cast_ofNat, pow_one, pow_two, sub_zero, one_mul, smul_eq_mul, hd1, hd2]
  norm_num

/-- The line derivative functions of `t ↦ ψ (quadU B c δ (A + t • H))` and their
explicit bounds. -/
lemma quadratic_line_derivatives
    {B : Matrix (Fin l) (Fin l) ℝ} (hB : B.IsHermitian)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {c δ : ℝ} (hδ : 0 < δ)
    (A H : Euc l) :
    let u : ℝ → ℝ := fun t => quadU B c δ (A + t • H)
    let g : ℝ → ℝ := fun t => ψ (u t)
    let a1 := 2 * ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, H⟫ / δ
    let a2 := matQuad B H / δ
    (∀ t, u t = quadU B c δ A + a1 * t + a2 * t ^ 2) ∧
    ContDiff ℝ 3 g ∧
    ∀ t, HasDerivAt g (iteratedDeriv 1 ψ (u t) * (a1 + 2 * a2 * t)) t ∧
      HasDerivAt (fun s => iteratedDeriv 1 ψ (u s) * (a1 + 2 * a2 * s))
        (iteratedDeriv 2 ψ (u t) * (a1 + 2 * a2 * t) ^ 2 +
          2 * a2 * iteratedDeriv 1 ψ (u t)) t ∧
      HasDerivAt (fun s => iteratedDeriv 2 ψ (u s) * (a1 + 2 * a2 * s) ^ 2 +
          2 * a2 * iteratedDeriv 1 ψ (u s))
        (iteratedDeriv 3 ψ (u t) * (a1 + 2 * a2 * t) ^ 3 +
          6 * a2 * (a1 + 2 * a2 * t) * iteratedDeriv 2 ψ (u t)) t := by
  intro u g a1 a2
  have hu_line : ∀ t, u t = quadU B c δ A + a1 * t + a2 * t ^ 2 := by
    intro t
    have hline := matQuad_line B hB A H t
    have hsymm := inner_toEuclideanCLM_selfAdjoint B hB A H
    simp only [u, quadU, a1, a2, hline, hsymm]
    field_simp [hδ.ne']
    ring
  have hpoly : ContDiff ℝ 3 (fun t : ℝ => quadU B c δ A + a1 * t + a2 * t ^ 2) := by
    have h1 : ContDiff ℝ 3 (fun t : ℝ => quadU B c δ A + a1 * t) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℝ 3 (fun t : ℝ => a2 * t ^ 2) :=
      contDiff_const.mul (contDiff_id.pow 2)
    exact h1.add h2
  have hgcont : ContDiff ℝ 3 g := by
    have hEq : g = ψ ∘ (fun t : ℝ => quadU B c δ A + a1 * t + a2 * t ^ 2) := by
      funext t; simp [g, hu_line t]
    rw [hEq]
    exact hψ.comp hpoly
  have hderivs : ∀ t, HasDerivAt g (iteratedDeriv 1 ψ (u t) * (a1 + 2 * a2 * t)) t ∧
      HasDerivAt (fun s => iteratedDeriv 1 ψ (u s) * (a1 + 2 * a2 * s))
        (iteratedDeriv 2 ψ (u t) * (a1 + 2 * a2 * t) ^ 2 +
          2 * a2 * iteratedDeriv 1 ψ (u t)) t ∧
      HasDerivAt (fun s => iteratedDeriv 2 ψ (u s) * (a1 + 2 * a2 * s) ^ 2 +
          2 * a2 * iteratedDeriv 1 ψ (u s))
        (iteratedDeriv 3 ψ (u t) * (a1 + 2 * a2 * t) ^ 3 +
          6 * a2 * (a1 + 2 * a2 * t) * iteratedDeriv 2 ψ (u t)) t := by
    intro t
    have h := derivatives_comp_poly2 hψ (quadU B c δ A) a1 a2 t
    -- identify u with the polynomial
    have hu_eq : u = (fun s => quadU B c δ A + a1 * s + a2 * s ^ 2) := funext hu_line
    have hg_eq : g = (fun s => ψ ((fun s => quadU B c δ A + a1 * s + a2 * s ^ 2) s)) := by
      funext s
      change ψ (u s) = ψ (quadU B c δ A + a1 * s + a2 * s ^ 2)
      rw [hu_line s]
    simpa [hu_eq, hg_eq, Function.comp_def] using h
  refine ⟨hu_line, hgcont, hderivs⟩

lemma quadEll_smul (B : Matrix (Fin l) (Fin l) ℝ) (ψ : ℝ → ℝ) (c δ s : ℝ)
    (A z : Euc l) :
    quadEll B ψ c δ A (s • z) = s * quadEll B ψ c δ A z := by
  simp [quadEll, real_inner_smul_right]
  ring

lemma matQuad_smul_right (B : Matrix (Fin l) (Fin l) ℝ) (s : ℝ) (z : Euc l) :
    matQuad B (s • z) = s ^ 2 * matQuad B z := by
  simp [matQuad, real_inner_smul_left, real_inner_smul_right]
  ring

lemma quadQ_smul (B : Matrix (Fin l) (Fin l) ℝ) (ψ : ℝ → ℝ) (c δ s : ℝ)
    (A z : Euc l) :
    quadQ B ψ c δ A (s • z) = s ^ 2 * quadQ B ψ c δ A z := by
  simp [quadQ, real_inner_smul_right, matQuad_smul_right]
  ring

/-- Explicit third-order Taylor bound for `x ↦ ψ((q_B(x) - c)/δ)` along
`A + s z`. -/
lemma quadratic_taylor_bound
    {B : Matrix (Fin l) (Fin l) ℝ} (hB : B.IsHermitian)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ)
    {c δ CB K2 K3 s : ℝ} (hδ : 0 < δ) (hCB : 0 ≤ CB)
    (hBop : ∀ x : Euc l,
      ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B x‖ ≤ CB * ‖x‖)
    (hK2 : ∀ x : ℝ, |iteratedDeriv 2 ψ x| ≤ K2)
    (hK3 : ∀ x : ℝ, |iteratedDeriv 3 ψ x| ≤ K3) :
    ∀ A z : Euc l,
      |ψ (quadU B c δ (A + s • z)) - ψ (quadU B c δ A)
          - s * quadEll B ψ c δ A z - s ^ 2 * quadQ B ψ c δ A z| ≤
        (8 * K3 * CB ^ 3 / δ ^ 3) * (‖A‖ + ‖s • z‖) ^ 3 * ‖s • z‖ ^ 3 +
          (12 * K2 * CB ^ 2 / δ ^ 2) * (‖A‖ + ‖s • z‖) * ‖s • z‖ ^ 3 := by
  classical
  intro A z
  let H : Euc l := s • z
  let u : ℝ → ℝ := fun t => quadU B c δ (A + t • H)
  let g : ℝ → ℝ := fun t => ψ (u t)
  let a1 := 2 * ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, H⟫ / δ
  let a2 := matQuad B H / δ
  obtain ⟨hu_line, hgcont, hderivs⟩ := quadratic_line_derivatives hB hψ hδ A H
  -- derivative identifications for g
  have hg1 : iteratedDeriv 1 g = fun t => iteratedDeriv 1 ψ (u t) * (a1 + 2 * a2 * t) := by
    funext t
    rw [iteratedDeriv_one]
    exact (hderivs t).1.deriv
  have hg2 : iteratedDeriv 2 g =
      fun t => iteratedDeriv 2 ψ (u t) * (a1 + 2 * a2 * t) ^ 2 +
        2 * a2 * iteratedDeriv 1 ψ (u t) := by
    have hderiv_g1 : deriv (iteratedDeriv 1 g) =
        fun t => iteratedDeriv 2 ψ (u t) * (a1 + 2 * a2 * t) ^ 2 +
          2 * a2 * iteratedDeriv 1 ψ (u t) := by
      funext t
      rw [hg1]
      exact (hderivs t).2.1.deriv
    rw [show iteratedDeriv 2 g = deriv (iteratedDeriv 1 g) from
      iteratedDeriv_succ (n := 1) (f := g)]
    exact hderiv_g1
  have hg3 : iteratedDeriv 3 g =
      fun t => iteratedDeriv 3 ψ (u t) * (a1 + 2 * a2 * t) ^ 3 +
        6 * a2 * (a1 + 2 * a2 * t) * iteratedDeriv 2 ψ (u t) := by
    have hderiv_g2 : deriv (iteratedDeriv 2 g) =
        fun t => iteratedDeriv 3 ψ (u t) * (a1 + 2 * a2 * t) ^ 3 +
          6 * a2 * (a1 + 2 * a2 * t) * iteratedDeriv 2 ψ (u t) := by
      funext t
      rw [hg2]
      exact (hderivs t).2.2.deriv
    rw [show iteratedDeriv 3 g = deriv (iteratedDeriv 2 g) from
      iteratedDeriv_succ (n := 2) (f := g)]
    exact hderiv_g2
  -- bounds on the polynomial coefficients a1,a2
  have hAnorm : ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A‖ ≤ CB * ‖A‖ := hBop A
  have hHnorm : ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B H‖ ≤ CB * ‖H‖ := hBop H
  have hinner_bd : |⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, H⟫| ≤
      CB * ‖A‖ * ‖H‖ := by
    calc |⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, H⟫|
        ≤ ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A‖ * ‖H‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (CB * ‖A‖) * ‖H‖ :=
          mul_le_mul_of_nonneg_right hAnorm (norm_nonneg H)
  have ha1_bd : |a1| ≤ 2 * CB * ‖A‖ * ‖H‖ / δ := by
    dsimp [a1]
    rw [abs_div, abs_of_pos hδ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc (2 * |⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, H⟫|) / δ
        ≤ (2 * (CB * ‖A‖ * ‖H‖)) / δ := by gcongr
      _ = 2 * CB * ‖A‖ * ‖H‖ / δ := by ring
  have hquad_bd : |matQuad B H| ≤ CB * ‖H‖ ^ 2 := by
    rw [matQuad]
    calc |⟪H, Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B H⟫|
        ≤ ‖H‖ * ‖Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B H‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ ‖H‖ * (CB * ‖H‖) := by
          refine mul_le_mul_of_nonneg_left hHnorm (norm_nonneg H)
      _ = CB * ‖H‖ ^ 2 := by ring
  have ha2_bd : |a2| ≤ CB * ‖H‖ ^ 2 / δ := by
    dsimp [a2]
    rw [abs_div, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right hquad_bd hδ.le
  -- bound on the third line derivative on [0,1]
  have hK3nn : 0 ≤ K3 := le_trans (abs_nonneg _) (hK3 0)
  have hK2nn : 0 ≤ K2 := le_trans (abs_nonneg _) (hK2 0)
  have hthird_bd : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(fun t => iteratedDeriv 3 ψ (u t) * (a1 + 2 * a2 * t) ^ 3 +
        6 * a2 * (a1 + 2 * a2 * t) * iteratedDeriv 2 ψ (u t)) y| ≤
        (8 * K3 * CB ^ 3 / δ ^ 3) * (‖A‖ + ‖H‖) ^ 3 * ‖H‖ ^ 3 +
          (12 * K2 * CB ^ 2 / δ ^ 2) * (‖A‖ + ‖H‖) * ‖H‖ ^ 3 := by
    intro y hy
    have hyabs : |y| ≤ 1 := by
      rcases hy with ⟨hy0, hy1⟩
      rw [abs_of_nonneg hy0]; exact hy1
    have hu'_bd : |a1 + 2 * a2 * y| ≤ 2 * CB * (‖A‖ + ‖H‖) * ‖H‖ / δ := by
      calc |a1 + 2 * a2 * y| ≤ |a1| + |2 * a2 * y| := abs_add_le _ _
        _ = |a1| + 2 * |a2| * |y| := by
            congr 1
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 2 * CB * ‖A‖ * ‖H‖ / δ + 2 * (CB * ‖H‖ ^ 2 / δ) * 1 := by
            refine add_le_add ha1_bd ?_
            exact mul_le_mul (mul_le_mul_of_nonneg_left ha2_bd (by norm_num))
              hyabs (abs_nonneg _) (by positivity)
        _ = 2 * CB * (‖A‖ + ‖H‖) * ‖H‖ / δ := by
            field_simp [hδ.ne']
    have hthird : |iteratedDeriv 3 ψ (u y) * (a1 + 2 * a2 * y) ^ 3 +
        6 * a2 * (a1 + 2 * a2 * y) * iteratedDeriv 2 ψ (u y)| ≤
        K3 * (2 * CB * (‖A‖ + ‖H‖) * ‖H‖ / δ) ^ 3 +
          6 * (CB * ‖H‖ ^ 2 / δ) * (2 * CB * (‖A‖ + ‖H‖) * ‖H‖ / δ) * K2 := by
      calc |iteratedDeriv 3 ψ (u y) * (a1 + 2 * a2 * y) ^ 3 +
            6 * a2 * (a1 + 2 * a2 * y) * iteratedDeriv 2 ψ (u y)|
          ≤ |iteratedDeriv 3 ψ (u y) * (a1 + 2 * a2 * y) ^ 3| +
              |6 * a2 * (a1 + 2 * a2 * y) * iteratedDeriv 2 ψ (u y)| :=
            abs_add_le _ _
        _ ≤ K3 * (2 * CB * (‖A‖ + ‖H‖) * ‖H‖ / δ) ^ 3 +
              6 * (CB * ‖H‖ ^ 2 / δ) * (2 * CB * (‖A‖ + ‖H‖) * ‖H‖ / δ) * K2 := by
            refine add_le_add ?_ ?_
            · rw [abs_mul, abs_pow]
              exact mul_le_mul (hK3 (u y))
                (pow_le_pow_left₀ (abs_nonneg _) hu'_bd 3)
                (pow_nonneg (abs_nonneg _) 3) hK3nn
            · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
              have hstep : |a2| * |a1 + 2 * a2 * y| * |iteratedDeriv 2 ψ (u y)| ≤
                  (CB * ‖H‖ ^ 2 / δ) * (2 * CB * (‖A‖ + ‖H‖) * ‖H‖ / δ) * K2 := by
                refine mul_le_mul (mul_le_mul ha2_bd hu'_bd (abs_nonneg _) (by positivity))
                  (hK2 (u y)) (abs_nonneg _) (by positivity)
              calc 6 * |a2| * |a1 + 2 * a2 * y| * |iteratedDeriv 2 ψ (u y)|
                  = 6 * (|a2| * |a1 + 2 * a2 * y| * |iteratedDeriv 2 ψ (u y)|) := by ring
                _ ≤ 6 * ((CB * ‖H‖ ^ 2 / δ) * (2 * CB * (‖A‖ + ‖H‖) * ‖H‖ / δ) * K2) := by
                    gcongr
                _ = 6 * (CB * ‖H‖ ^ 2 / δ) * (2 * CB * (‖A‖ + ‖H‖) * ‖H‖ / δ) * K2 := by ring
    refine hthird.trans ?_
    -- simplify the constants
    have hδ0 : δ ≠ 0 := hδ.ne'
    have hsimp : K3 * (2 * CB * (‖A‖ + ‖H‖) * ‖H‖ / δ) ^ 3 +
        6 * (CB * ‖H‖ ^ 2 / δ) * (2 * CB * (‖A‖ + ‖H‖) * ‖H‖ / δ) * K2 =
        (8 * K3 * CB ^ 3 / δ ^ 3) * (‖A‖ + ‖H‖) ^ 3 * ‖H‖ ^ 3 +
          (12 * K2 * CB ^ 2 / δ ^ 2) * (‖A‖ + ‖H‖) * ‖H‖ ^ 3 := by
      field_simp [hδ0]
      ring
    rw [← hsimp]
  -- apply Taylor's theorem with the mean-value remainder bound
  have hgContOn : ContDiffOn ℝ ((2 : ℕ) + 1) g (Set.Icc (0 : ℝ) 1) := by
    have h3 : ContDiffOn ℝ (3 : ℕ) g (Set.Icc (0 : ℝ) 1) := hgcont.contDiffOn
    convert h3 using 2
    norm_num
  have hx : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hU : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hCbound : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin 3 g (Set.Icc (0 : ℝ) 1) y‖ ≤
        (8 * K3 * CB ^ 3 / δ ^ 3) * (‖A‖ + ‖H‖) ^ 3 * ‖H‖ ^ 3 +
          (12 * K2 * CB ^ 2 / δ ^ 2) * (‖A‖ + ‖H‖) * ‖H‖ ^ 3 := by
    intro y hy
    have hg3_at : iteratedDeriv 3 g y =
        iteratedDeriv 3 ψ (u y) * (a1 + 2 * a2 * y) ^ 3 +
          6 * a2 * (a1 + 2 * a2 * y) * iteratedDeriv 2 ψ (u y) := by
      rw [hg3]
    have hwithin := iteratedDerivWithin_eq_iteratedDeriv hU hgcont.contDiffAt hy
    rw [hwithin, hg3_at, Real.norm_eq_abs]
    exact hthird_bd y hy
  have hrem := taylor_mean_remainder_bound (f := g) (a := 0) (b := 1)
    (C := (8 * K3 * CB ^ 3 / δ ^ 3) * (‖A‖ + ‖H‖) ^ 3 * ‖H‖ ^ 3 +
      (12 * K2 * CB ^ 2 / δ ^ 2) * (‖A‖ + ‖H‖) * ‖H‖ ^ 3)
    hgContOn hx hCbound
  -- identify the Taylor polynomial
  have hpoly := taylorWithinEval_two_zero_one g hgcont
  have hg0 : g 0 = ψ (quadU B c δ A) := by
    simp [g, u, H]
  have hg1zero : iteratedDeriv 1 g 0 = s * quadEll B ψ c δ A z := by
    rw [hg1]
    simp only [mul_zero, add_zero]
    have ha1 : a1 = s * (2 * ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, z⟫ / δ) := by
      dsimp [a1, H]
      rw [real_inner_smul_right]
      ring
    have hu0 : u 0 = quadU B c δ A := by simp [u, H]
    rw [hu0, ha1]
    simp only [quadEll]
    ring
  have hg2zero : iteratedDeriv 2 g 0 = 2 * (s ^ 2 * quadQ B ψ c δ A z) := by
    rw [hg2]
    simp only [mul_zero, add_zero, pow_one]
    have ha1 : a1 = s * (2 * ⟪Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B A, z⟫ / δ) := by
      dsimp [a1, H]
      rw [real_inner_smul_right]
      ring
    have ha2 : a2 = s ^ 2 * (matQuad B z / δ) := by
      dsimp [a2, H]
      rw [matQuad_smul_right]
      ring
    have hu0 : u 0 = quadU B c δ A := by simp [u, H]
    rw [hu0, ha1, ha2]
    simp only [quadQ]
    ring
  have hteq : taylorWithinEval g 2 (Set.Icc (0 : ℝ) 1) 0 1 =
      ψ (quadU B c δ A) + s * quadEll B ψ c δ A z +
        s ^ 2 * quadQ B ψ c δ A z := by
    rw [hpoly, hg0, hg1zero, hg2zero]
    ring
  have hg_one : g 1 = ψ (quadU B c δ (A + s • z)) := by
    simp [g, u, H, one_smul]
  have hrem' : |g 1 - taylorWithinEval g 2 (Set.Icc (0 : ℝ) 1) 0 1| ≤
      (8 * K3 * CB ^ 3 / δ ^ 3) * (‖A‖ + ‖H‖) ^ 3 * ‖H‖ ^ 3 +
        (12 * K2 * CB ^ 2 / δ ^ 2) * (‖A‖ + ‖H‖) * ‖H‖ ^ 3 := by
    have hnorm : ‖g 1 - taylorWithinEval g 2 (Set.Icc (0 : ℝ) 1) 0 1‖ ≤
        ((8 * K3 * CB ^ 3 / δ ^ 3) * (‖A‖ + ‖H‖) ^ 3 * ‖H‖ ^ 3 +
          (12 * K2 * CB ^ 2 / δ ^ 2) * (‖A‖ + ‖H‖) * ‖H‖ ^ 3) * (1 - 0) ^ 3 /
            ((Nat.factorial 2 : ℕ) : ℝ) := hrem
    have hsimp : ((8 * K3 * CB ^ 3 / δ ^ 3) * (‖A‖ + ‖H‖) ^ 3 * ‖H‖ ^ 3 +
          (12 * K2 * CB ^ 2 / δ ^ 2) * (‖A‖ + ‖H‖) * ‖H‖ ^ 3) * (1 - 0) ^ 3 /
            ((Nat.factorial 2 : ℕ) : ℝ) ≤
        (8 * K3 * CB ^ 3 / δ ^ 3) * (‖A‖ + ‖H‖) ^ 3 * ‖H‖ ^ 3 +
          (12 * K2 * CB ^ 2 / δ ^ 2) * (‖A‖ + ‖H‖) * ‖H‖ ^ 3 := by
      rw [show (1 : ℝ) - 0 = 1 by ring, one_pow, mul_one]
      have hfact : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hfact, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have hnonneg : 0 ≤ (8 * K3 * CB ^ 3 / δ ^ 3) * (‖A‖ + ‖H‖) ^ 3 * ‖H‖ ^ 3 +
          (12 * K2 * CB ^ 2 / δ ^ 2) * (‖A‖ + ‖H‖) * ‖H‖ ^ 3 := by positivity
      linarith [hnonneg]
    rw [Real.norm_eq_abs] at hnorm
    simpa [H] using hnorm.trans hsimp
  rw [hg_one, hteq] at hrem'
  rw [show ψ (quadU B c δ (A + s • z)) -
        (ψ (quadU B c δ A) + s * quadEll B ψ c δ A z + s ^ 2 * quadQ B ψ c δ A z) =
      ψ (quadU B c δ (A + s • z)) - ψ (quadU B c δ A) -
        s * quadEll B ψ c δ A z - s ^ 2 * quadQ B ψ c δ A z by ring] at hrem'
  simpa [H] using hrem'

end

end RieszChaos.PathLossMixture
