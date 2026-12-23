module

public import VPFPChaos.Limit.LinSol
public import VPFPChaos.Limit.Backward
public import VPFPChaos.Limit.MeshLemma
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Dual Duhamel formula (blueprint `Limit.lean`, group M1)

`dual_duhamel`: for a linear solution `(f, E)` on `[0,T]`, `T ≤ 1`, and a bounded Borel `G`
on phase space (periodic on the torus), `∫ G df_t = ∫ P_t G df_in + ∫_0^t ∫ E_s · ∇_v P_{t-s} G df_s ds`.

Stage (1) (`dd_weak_fixed`): the fixed-time weak form extends from phase tests to smooth
Gaussian-decaying test functions, by dilated cut-offs `χ(R⁻¹ v)` and dominated convergence.
Helpers are prefixed `dd_`. The statement `dual_duhamel` is still a stub (`sorry`).
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-- Existence of a smooth compactly supported cut-off on `Pos`: values in `[0,1]`, equal to `1`
on a ball of radius `a > 0` and `0` outside a ball of radius `b > a`. -/
theorem dd_bump_exists : ∃ (χ : Pos → ℝ) (a b : ℝ), 0 < a ∧ a < b ∧
    ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ v, 0 ≤ χ v ∧ χ v ≤ 1) ∧
    (∀ v, ‖v‖ ≤ a → χ v = 1) ∧ (∀ v, b ≤ ‖v‖ → χ v = 0) := by
  let B : ContDiffBump (0 : Pos) := default
  refine ⟨B, B.rIn, B.rOut, B.rIn_pos, B.rIn_lt_rOut, B.contDiff, B.hasCompactSupport,
    fun v => ⟨B.nonneg, B.le_one⟩, fun v hv => ?_, fun v hv => ?_⟩
  · apply B.one_of_mem_closedBall
    rwa [mem_closedBall_zero_iff]
  · apply B.zero_of_le_dist
    rwa [dist_zero_right]


/-- Bounded real-valued continuous compactly supported maps are bounded. -/
theorem dd_bdd_real {g : Pos → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    ∃ C : ℝ, ∀ u, |g u| ≤ C := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hs
  exact ⟨C, fun u => by simpa [Real.norm_eq_abs] using hC u⟩

/-- Evaluation of a first derivative on a fixed vector is bounded. -/
theorem dd_fderiv_eval_bound {χ : Pos → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : HasCompactSupport χ)
    (e : Pos) : ∃ C : ℝ, ∀ u, |fderiv ℝ χ u e| ≤ C := by
  have hc : Continuous (fun u => fderiv ℝ χ u e) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs1 : HasCompactSupport (fderiv ℝ χ) := HasCompactSupport.fderiv (𝕜 := ℝ) hs
  have hsg : HasCompactSupport (fun u => fderiv ℝ χ u e) :=
    hs1.comp_left (g := fun A : Pos →L[ℝ] ℝ => A e) (by simp)
  exact dd_bdd_real hc hsg

/-- Evaluation of a second derivative on a fixed pair of vectors is bounded. -/
theorem dd_fderiv2_eval_bound {χ : Pos → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : HasCompactSupport χ)
    (e : Pos) : ∃ C : ℝ, ∀ u, |fderiv ℝ (fderiv ℝ χ) u e e| ≤ C := by
  have hd1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ χ) :=
    ContDiff.fderiv_right hχ (m := (⊤ : ℕ∞)) (by simp)
  have hc : Continuous (fun u => fderiv ℝ (fderiv ℝ χ) u e e) :=
    ((hd1.continuous_fderiv (by simp)).clm_apply continuous_const).clm_apply continuous_const
  have hs1 : HasCompactSupport (fderiv ℝ χ) := HasCompactSupport.fderiv (𝕜 := ℝ) hs
  have hs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ χ)) := HasCompactSupport.fderiv (𝕜 := ℝ) hs1
  have hsg : HasCompactSupport (fun u => fderiv ℝ (fderiv ℝ χ) u e e) :=
    hs2.comp_left (g := fun A : Pos →L[ℝ] (Pos →L[ℝ] ℝ) => A e e) (by simp)
  exact dd_bdd_real hc hsg


/-- First derivative of `w ↦ χ (c • w)`. -/
theorem dd_scale_fderiv {χ : Pos → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (c : ℝ) (w : Pos) :
    fderiv ℝ (fun w : Pos => χ (c • w)) w = c • fderiv ℝ χ (c • w) := by
  have hL : HasFDerivAt (fun w : Pos => c • w) (c • ContinuousLinearMap.id ℝ Pos) w :=
    (hasFDerivAt_id w).const_smul c
  have hd : DifferentiableAt ℝ χ (c • w) := (hχ.differentiable (by simp)) _
  have h2 : HasFDerivAt (fun w : Pos => χ (c • w)) ((fderiv ℝ χ (c • w)).comp (c • ContinuousLinearMap.id ℝ Pos)) w :=
    hd.hasFDerivAt.comp w hL
  rw [h2.fderiv]
  ext v
  simp

/-- Second derivative of the scaled function, evaluated on a pair of vectors. -/
theorem dd_scale_fderiv2 {χ : Pos → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (c : ℝ) (u e : Pos) :
    fderiv ℝ (fderiv ℝ (fun w : Pos => χ (c • w))) u e e =
      c * c * fderiv ℝ (fderiv ℝ χ) (c • u) e e := by
  have hfun : fderiv ℝ (fun w : Pos => χ (c • w)) = fun w => c • fderiv ℝ χ (c • w) :=
    funext fun w => dd_scale_fderiv hχ c w
  have hd1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ χ) :=
    ContDiff.fderiv_right hχ (m := (⊤ : ℕ∞)) (by simp)
  have hL : HasFDerivAt (fun w : Pos => c • w) (c • ContinuousLinearMap.id ℝ Pos) u :=
    (hasFDerivAt_id u).const_smul c
  have hF : HasFDerivAt (fun w : Pos => fderiv ℝ χ (c • w))
      ((fderiv ℝ (fderiv ℝ χ) (c • u)).comp (c • ContinuousLinearMap.id ℝ Pos)) u :=
    ((hd1.differentiable (by simp)) _).hasFDerivAt.comp u hL
  have hG : HasFDerivAt (fun w : Pos => c • fderiv ℝ χ (c • w))
      (c • ((fderiv ℝ (fderiv ℝ χ) (c • u)).comp (c • ContinuousLinearMap.id ℝ Pos))) u :=
    hF.const_smul c
  rw [hfun, hG.fderiv]
  simp [smul_smul]


/-- Second directional derivative of a product of real functions on `Pos`. -/
theorem dd_fderiv2_mul {f g : Pos → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (u e : Pos) :
    fderiv ℝ (fderiv ℝ (fun w => f w * g w)) u e e =
      f u * fderiv ℝ (fderiv ℝ g) u e e + g u * fderiv ℝ (fderiv ℝ f) u e e
        + 2 * (fderiv ℝ f u e * fderiv ℝ g u e) := by
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hdg : Differentiable ℝ g := hg.differentiable (by simp)
  have hd1f : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := ContDiff.fderiv_right hf (m := (⊤ : ℕ∞)) (by simp)
  have hd1g : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := ContDiff.fderiv_right hg (m := (⊤ : ℕ∞)) (by simp)
  have hfun : fderiv ℝ (fun w => f w * g w) =
      fun w => f w • fderiv ℝ g w + g w • fderiv ℝ f w :=
    funext fun w => by
      rw [show (fun w => f w * g w) = f * g from rfl, fderiv_mul (hdf w) (hdg w)]
  -- derivative of `w ↦ f w • Dg w`
  have hA : HasFDerivAt (fun w => f w • fderiv ℝ g w)
      (f u • fderiv ℝ (fderiv ℝ g) u + (fderiv ℝ f u).smulRight (fderiv ℝ g u)) u :=
    (hdf u).hasFDerivAt.smul ((hd1g.differentiable (by simp)) u).hasFDerivAt
  have hB : HasFDerivAt (fun w => g w • fderiv ℝ f w)
      (g u • fderiv ℝ (fderiv ℝ f) u + (fderiv ℝ g u).smulRight (fderiv ℝ f u)) u :=
    (hdg u).hasFDerivAt.smul ((hd1f.differentiable (by simp)) u).hasFDerivAt
  rw [hfun]
  have hsum : HasFDerivAt (fun w => f w • fderiv ℝ g w + g w • fderiv ℝ f w)
      (f u • fderiv ℝ (fderiv ℝ g) u + (fderiv ℝ f u).smulRight (fderiv ℝ g u) +
        (g u • fderiv ℝ (fderiv ℝ f) u + (fderiv ℝ g u).smulRight (fderiv ℝ f u))) u :=
    hA.add hB
  rw [hsum.fderiv]
  simp [smul_eq_mul]
  ring

/-- Laplacian of a product of real functions on `Pos`, in terms of the basis. -/
theorem dd_laplacian_mul {f g : Pos → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (u : Pos) :
    Laplacian.laplacian (fun w => f w * g w) u =
      f u * Laplacian.laplacian g u + g u * Laplacian.laplacian f u
        + 2 * ∑ i : Fin (Module.finrank ℝ Pos),
            fderiv ℝ f u (stdOrthonormalBasis ℝ Pos i) * fderiv ℝ g u (stdOrthonormalBasis ℝ Pos i) := by
  rw [laplacian_eq_fderiv_diag, laplacian_eq_fderiv_diag g, laplacian_eq_fderiv_diag f]
  simp only [dd_fderiv2_mul hf hg, Finset.sum_add_distrib, Finset.mul_sum]


/-- Gaussian times linear growth is uniformly bounded. -/
theorem dd_gauss_bdd {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (1 + |r|) * Real.exp (-c * r ^ 2) ≤ 2 + 1 / c := by
  have hx : 0 ≤ c * r ^ 2 := by positivity
  have hexp : c * r ^ 2 + 1 ≤ Real.exp (c * r ^ 2) := by linarith [Real.add_one_le_exp (c * r ^ 2)]
  have hpos : 0 < Real.exp (c * r ^ 2) := Real.exp_pos _
  have hne : Real.exp (-c * r ^ 2) = (Real.exp (c * r ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have h1 : (1 + c * r ^ 2) * Real.exp (-c * r ^ 2) ≤ 1 := by
    rw [hne, mul_inv_le_iff₀ hpos]
    linarith
  have h2 : 1 + |r| ≤ (2 + 1 / c) * (1 + c * r ^ 2) := by
    have hab : |r| ≤ 1 + r ^ 2 := by
      nlinarith [sq_abs r, abs_nonneg r, sq_nonneg (|r| - 1)]
    have hinv : 0 ≤ 1 / c := by positivity
    have : (1 / c) * (c * r ^ 2) = r ^ 2 := by field_simp
    nlinarith [sq_nonneg r, mul_nonneg hinv (sq_nonneg r)]
  have hE : 0 ≤ Real.exp (-c * r ^ 2) := (Real.exp_pos _).le
  calc (1 + |r|) * Real.exp (-c * r ^ 2) ≤ ((2 + 1 / c) * (1 + c * r ^ 2)) * Real.exp (-c * r ^ 2) :=
        mul_le_mul_of_nonneg_right h2 hE
    _ = (2 + 1 / c) * ((1 + c * r ^ 2) * Real.exp (-c * r ^ 2)) := by ring
    _ ≤ (2 + 1 / c) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 + 1 / c := mul_one _

/-- Gradient of a product with a scalar-valued function. -/
theorem dd_gradient_mul {f g : Pos → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (u : Pos) :
    gradient (fun w => f w * g w) u = f u • gradient g u + g u • gradient f u := by
  unfold gradient
  rw [show (fun w => f w * g w) = f * g from rfl, fderiv_mul (hf u) (hg u)]
  rw [map_add, map_smul, map_smul]


/-- Uniform bound on the operator norm of the first derivative of a compactly supported smooth map. -/
theorem dd_fderiv_norm_bound {χ : Pos → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : HasCompactSupport χ) :
    ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ u : Pos, ‖fderiv ℝ χ u‖ ≤ C1 := by
  have hc1 : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have hs1 : HasCompactSupport (fderiv ℝ χ) := HasCompactSupport.fderiv (𝕜 := ℝ) hs
  obtain ⟨C1, h1⟩ := (hc1.norm).bounded_above_of_compact_support (hs1.norm)
  refine ⟨max C1 0, le_max_right _ _, fun u => ?_⟩
  exact (by simpa [Real.norm_eq_abs, abs_norm] using h1 u : ‖fderiv ℝ χ u‖ ≤ C1).trans (le_max_left _ _)


theorem dd_norm_gradient_eq (g : Pos → ℝ) (u : Pos) :
    ‖gradient g u‖ = ‖fderiv ℝ g u‖ := by
  unfold gradient
  exact LinearIsometryEquiv.norm_map _ _

theorem dd_fderiv_apply_le_gradient (g : Pos → ℝ) (u e : Pos) :
    |fderiv ℝ g u e| ≤ ‖gradient g u‖ * ‖e‖ := by
  have h : fderiv ℝ g u e = inner ℝ (gradient g u) e := by
    unfold gradient
    rw [InnerProductSpace.toDual_symm_apply]
  rw [h]
  have := abs_real_inner_le_norm (gradient g u) e
  exact this

theorem dd_gradient_const_mul (k : ℝ) (f : Pos → ℝ) (hf : Differentiable ℝ f) (x : Pos) :
    gradient (fun y => k * f y) x = k • gradient f x := by
  unfold gradient
  rw [fderiv_const_mul (hf x), map_smul]

/-- Gradient of the dilated cut-off has a uniform bound for `R ≥ 1`. -/
theorem dd_scale_gradient_bound {χ : Pos → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {C1 : ℝ} (hC1 : 0 ≤ C1)
    (hb : ∀ u : Pos, ‖fderiv ℝ χ u‖ ≤ C1) {R : ℝ} (hR : 1 ≤ R) (u : Pos) :
    ‖gradient (fun w => χ (R⁻¹ • w)) u‖ ≤ C1 := by
  have hR0 : 0 < R := by linarith
  rw [dd_norm_gradient_eq, dd_scale_fderiv hχ]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le)]
  have hinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  calc R⁻¹ * ‖fderiv ℝ χ (R⁻¹ • u)‖ ≤ 1 * C1 :=
        mul_le_mul hinv (hb _) (norm_nonneg _) zero_le_one
    _ = C1 := one_mul C1

/-- Laplacian of the dilated cut-off is bounded by the sum of basis second-derivative bounds. -/
theorem dd_scale_lap_bound {χ : Pos → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {C : Fin (Module.finrank ℝ Pos) → ℝ}
    (hC : ∀ i : Fin (Module.finrank ℝ Pos), ∀ u : Pos,
      |fderiv ℝ (fderiv ℝ χ) u (stdOrthonormalBasis ℝ Pos i) (stdOrthonormalBasis ℝ Pos i)| ≤ C i)
    (hC0 : ∀ i, 0 ≤ C i) {R : ℝ} (hR : 1 ≤ R) (u : Pos) :
    |Laplacian.laplacian (fun w => χ (R⁻¹ • w)) u| ≤ ∑ i, C i := by
  have hR0 : 0 < R := by linarith
  have hc2 : (R⁻¹) * R⁻¹ ≤ 1 := by
    have h1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    have h0 : 0 ≤ R⁻¹ := inv_nonneg.2 hR0.le
    nlinarith
  rw [laplacian_eq_fderiv_diag]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [dd_scale_fderiv2 hχ]
  rw [abs_mul, abs_mul]
  have hA : |R⁻¹ * R⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 hR0.le) (inv_nonneg.2 hR0.le))]
    exact hc2
  calc |R⁻¹| * |R⁻¹| * |fderiv ℝ (fderiv ℝ χ) (R⁻¹ • u) (stdOrthonormalBasis ℝ Pos i) (stdOrthonormalBasis ℝ Pos i)|
      ≤ 1 * C i := by
        have h1 : |R⁻¹| * |R⁻¹| ≤ 1 := by
          rw [← abs_mul]; exact hA
        exact mul_le_mul h1 (hC i _) (abs_nonneg _) zero_le_one
    _ = C i := one_mul _




theorem dd_fderiv_slice_x {φ : Phase → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x v : Pos) :
    fderiv ℝ (fun w : Pos => φ (w, v)) x = rightCompL (ContinuousLinearMap.inl ℝ Pos Pos)
      (fderiv ℝ φ (x, v)) := by
  have h1 : HasFDerivAt (fun w : Pos => ((w, v) : Phase)) (ContinuousLinearMap.inl ℝ Pos Pos) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have h2 : HasFDerivAt φ (fderiv ℝ φ (x, v)) (x, v) :=
    ((hφ.differentiable (by simp)) (x, v)).hasFDerivAt
  have h3 := h2.comp x h1
  rw [show (fun w : Pos => φ (w, v)) = φ ∘ (fun w : Pos => ((w, v) : Phase)) from rfl, h3.fderiv,
    rightCompL_apply]

theorem dd_fderiv_slice_v {φ : Phase → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x v : Pos) :
    fderiv ℝ (fun w : Pos => φ (x, w)) v = rightCompL (ContinuousLinearMap.inr ℝ Pos Pos)
      (fderiv ℝ φ (x, v)) := by
  have h1 : HasFDerivAt (fun w : Pos => ((x, w) : Phase)) (ContinuousLinearMap.inr ℝ Pos Pos) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have h2 : HasFDerivAt φ (fderiv ℝ φ (x, v)) (x, v) :=
    ((hφ.differentiable (by simp)) (x, v)).hasFDerivAt
  have h3 := h2.comp v h1
  rw [show (fun w : Pos => φ (x, w)) = φ ∘ (fun w : Pos => ((x, w) : Phase)) from rfl, h3.fderiv,
    rightCompL_apply]

/-- The Laplacian in `v` of a slice is the sum of the diagonal second derivatives. -/
theorem dd_lap_slice {φ : Phase → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (x v : Pos) :
    Laplacian.laplacian (fun v' : Pos => φ (x, v')) v =
      ∑ i : Fin (Module.finrank ℝ Pos), fderiv ℝ (fderiv ℝ φ) (x, v)
        (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
        (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)) := by
  have hdφ0 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := ContDiff.fderiv_right hφ (m := (⊤ : ℕ∞)) (by simp)
  have hfun : fderiv ℝ (fun v' : Pos => φ (x, v')) =
      fun v' => rightCompL (ContinuousLinearMap.inr ℝ Pos Pos) (fderiv ℝ φ (x, v')) :=
    funext fun v' => dd_fderiv_slice_v hφ x v'
  have hd1 : Differentiable ℝ (fun v' : Pos => fderiv ℝ φ (x, v')) :=
    (hdφ0.differentiable (by simp)).comp ((differentiable_const x).prodMk differentiable_id)
  have hG : Differentiable ℝ (fderiv ℝ (fun v' : Pos => φ (x, v'))) := by
    rw [hfun]
    exact (rightCompL (ContinuousLinearMap.inr ℝ Pos Pos) :
      (Phase →L[ℝ] ℝ) →L[ℝ] (Pos →L[ℝ] ℝ)).differentiable.comp hd1
  have hdφ : Differentiable ℝ (fderiv ℝ φ) := hdφ0.differentiable (by simp)
  rw [laplacian_eq_fderiv_diag]
  refine Finset.sum_congr rfl fun i _ => ?_
  set b := stdOrthonormalBasis ℝ Pos i with hb
  rw [← fderiv_apply_const' hG b v b]
  have hfun2 : (fun v' : Pos => fderiv ℝ (fun w : Pos => φ (x, w)) v' b) =
      fun v' => fderiv ℝ φ (x, v') (ContinuousLinearMap.inr ℝ Pos Pos b) := by
    funext v'
    rw [hfun]
    simp only [rightCompL_apply]
    rfl
  rw [hfun2]
  have hj : HasFDerivAt (fun v' : Pos => ((x, v') : Phase)) (ContinuousLinearMap.inr ℝ Pos Pos) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have hGd : HasFDerivAt (fun w : Phase => fderiv ℝ φ w (ContinuousLinearMap.inr ℝ Pos Pos b))
      (fderiv ℝ (fun w : Phase => fderiv ℝ φ w (ContinuousLinearMap.inr ℝ Pos Pos b)) (x, v)) (x, v) :=
    (((hdφ.clm_apply (differentiable_const _)) (x, v))).hasFDerivAt
  have hcomp := (hGd.comp v hj).fderiv
  rw [show (fun v' : Pos => fderiv ℝ φ (x, v') (ContinuousLinearMap.inr ℝ Pos Pos b)) =
      (fun w : Phase => fderiv ℝ φ w (ContinuousLinearMap.inr ℝ Pos Pos b)) ∘
        (fun v' : Pos => ((x, v') : Phase)) from rfl, hcomp]
  rw [ContinuousLinearMap.comp_apply, fderiv_apply_const' hdφ (ContinuousLinearMap.inr ℝ Pos Pos b) (x, v)
    (ContinuousLinearMap.inr ℝ Pos Pos b)]

/-- Continuity of the `x`-gradient of the slices. -/
theorem dd_grad_x_cont {φ : Phase → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (fun z : Phase => gradient (fun x => φ (x, z.2)) z.1) := by
  have hc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have e : (fun z : Phase => gradient (fun x => φ (x, z.2)) z.1) =
      fun z => (InnerProductSpace.toDual ℝ Pos).symm
        (rightCompL (ContinuousLinearMap.inl ℝ Pos Pos) (fderiv ℝ φ z)) := by
    funext z
    unfold gradient
    rw [dd_fderiv_slice_x hφ]
  rw [e]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp
    ((rightCompL (ContinuousLinearMap.inl ℝ Pos Pos)).continuous.comp hc)

/-- Continuity of the `v`-gradient of the slices. -/
theorem dd_grad_v_cont {φ : Phase → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (fun z : Phase => gradient (fun v => φ (z.1, v)) z.2) := by
  have hc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have e : (fun z : Phase => gradient (fun v => φ (z.1, v)) z.2) =
      fun z => (InnerProductSpace.toDual ℝ Pos).symm
        (rightCompL (ContinuousLinearMap.inr ℝ Pos Pos) (fderiv ℝ φ z)) := by
    funext z
    unfold gradient
    rw [dd_fderiv_slice_v hφ]
  rw [e]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp
    ((rightCompL (ContinuousLinearMap.inr ℝ Pos Pos)).continuous.comp hc)

/-- Continuity of the `v`-Laplacian of the slices. -/
theorem dd_lap_cont {φ : Phase → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Continuous (fun z : Phase => Laplacian.laplacian (fun v => φ (z.1, v)) z.2) := by
  have hdφ0 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := ContDiff.fderiv_right hφ (m := (⊤ : ℕ∞)) (by simp)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := hdφ0.continuous_fderiv (by simp)
  have e : (fun z : Phase => Laplacian.laplacian (fun v => φ (z.1, v)) z.2) =
      fun z => ∑ i : Fin (Module.finrank ℝ Pos), fderiv ℝ (fderiv ℝ φ) z
        (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
        (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)) := by
    funext z
    exact dd_lap_slice hφ z.1 z.2
  rw [e]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((hc2.clm_apply continuous_const).clm_apply continuous_const)


/-- Measurability of the drift-diffusion integrand for a smooth test and a Borel field. -/
theorem dd_pdeOp_meas (I : Interaction) {E : Pos → Pos} (hE : Measurable (fun z : Phase => E z.1))
    {φ : Phase → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Measurable (fun z : Phase => pdeOp I E φ z) := by
  unfold pdeOp
  have hx : Continuous (fun z : Phase => inner ℝ z.2 (gradient (fun x => φ (x, z.2)) z.1)) :=
    continuous_snd.inner (dd_grad_x_cont hφ)
  have hv : Measurable (fun z : Phase => inner ℝ (E z.1) (gradient (fun v => φ (z.1, v)) z.2)) :=
    hE.inner (dd_grad_v_cont hφ).measurable
  have hl : Continuous (fun z : Phase => I.σ * Laplacian.laplacian (fun v => φ (z.1, v)) z.2) :=
    continuous_const.mul (dd_lap_cont hφ)
  exact ((hx.measurable.add hv)).add hl.measurable

/-- Eventually, a fixed radius is below the dilated cut-off radius `(n+1) a`. -/
theorem dd_eventually_radius {a : ℝ} (ha : 0 < a) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, r < ((n : ℝ) + 1) * a := by
  refine eventually_atTop.2 ⟨⌈r / a⌉₊, fun n hn => ?_⟩
  have h1 : r / a ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h2 : r ≤ (n : ℝ) * a := by
    have := (div_le_iff₀ ha).1 h1
    linarith
  nlinarith

/-- Uniform bound on the drift-diffusion operator applied to the dilated cut-off test
`χ(R⁻¹ v) ψ_R(z)`, for `R ≥ 1`, uniform over a family `ψ_R` satisfying the hypotheses uniformly. -/
theorem dd_cut_fam_bound {χ : Pos → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hs : HasCompactSupport χ)
    (hχ01 : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1) {ψ : ℝ → Phase → ℝ} (hψ : ∀ R : ℝ, 1 ≤ R → ContDiff ℝ (⊤ : ℕ∞) (ψ R))
    {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ)
    (hG : ∀ R : ℝ, 1 ≤ R → ∀ z : Phase, |ψ R z| + ‖gradient (fun x => ψ R (x, z.2)) z.1‖
      + ‖gradient (fun v => ψ R (z.1, v)) z.2‖
      + |Laplacian.laplacian (fun v => ψ R (z.1, v)) z.2| ≤ K * Real.exp (-κ * ‖z.2‖ ^ 2))
    (S M : ℝ) (hS : 0 ≤ S) (hM : 0 ≤ M) :
    ∃ B : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ (s : ℝ) (E : Pos), |s| ≤ S → ‖E‖ ≤ M → ∀ z : Phase,
      |inner ℝ z.2 (gradient (fun x => χ (R⁻¹ • z.2) * ψ R (x, z.2)) z.1)
        + inner ℝ E (gradient (fun v => χ (R⁻¹ • v) * ψ R (z.1, v)) z.2)
        + s * Laplacian.laplacian (fun v => χ (R⁻¹ • v) * ψ R (z.1, v)) z.2| ≤ B := by
  obtain ⟨C1, hC1, hb1⟩ := dd_fderiv_norm_bound hχ hs
  have hC2i : ∀ i : Fin (Module.finrank ℝ Pos), ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Pos,
      |fderiv ℝ (fderiv ℝ χ) u (stdOrthonormalBasis ℝ Pos i) (stdOrthonormalBasis ℝ Pos i)| ≤ C := by
    intro i
    obtain ⟨C, hC⟩ := dd_fderiv2_eval_bound hχ hs (stdOrthonormalBasis ℝ Pos i)
    exact ⟨max C 0, le_max_right _ _, fun u => (hC u).trans (le_max_left _ _)⟩
  choose C2 hC20 hC2 using hC2i
  have hCsum0 : 0 ≤ ∑ i, C2 i := Finset.sum_nonneg fun i _ => hC20 i
  have hN0 : (0 : ℝ) ≤ (Module.finrank ℝ Pos : ℝ) := Nat.cast_nonneg _
  have hA0 : 0 ≤ M * (1 + C1) + S * (1 + ∑ i, C2 i + 2 * (Module.finrank ℝ Pos : ℝ) * C1) := by
    have h1 : 0 ≤ 1 + C1 := by linarith
    have h2 : 0 ≤ 1 + ∑ i, C2 i + 2 * (Module.finrank ℝ Pos : ℝ) * C1 := by
      have : 0 ≤ (Module.finrank ℝ Pos : ℝ) * C1 := mul_nonneg hN0 hC1
      linarith
    exact add_nonneg (mul_nonneg hM h1) (mul_nonneg hS h2)
  refine ⟨K * (2 + 1 / κ) + K * (M * (1 + C1) + S * (1 + ∑ i, C2 i + 2 * (Module.finrank ℝ Pos : ℝ) * C1)),
    fun R hR s E hs hE z => ?_⟩
  obtain ⟨w, v⟩ := z
  dsimp only at *
  have hR0 : 0 < R := by linarith
  have hRinv1 : |R⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.2 hR0.le)]; exact inv_le_one_of_one_le₀ hR
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fun u : Pos => χ (R⁻¹ • u)) :=
    hχ.comp (contDiff_id.const_smul R⁻¹)
  have hfd : Differentiable ℝ (fun u : Pos => χ (R⁻¹ • u)) := hf.differentiable (by simp)
  have hgc : ContDiff ℝ (⊤ : ℕ∞) (fun u : Pos => ψ R (w, u)) :=
    (hψ R hR).comp (contDiff_const.prodMk contDiff_id)
  have hgd : Differentiable ℝ (fun u : Pos => ψ R (w, u)) := hgc.differentiable (by simp)
  have hxc : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => ψ R (x, v)) :=
    (hψ R hR).comp (contDiff_id.prodMk contDiff_const)
  have hxd : Differentiable ℝ (fun x : Pos => ψ R (x, v)) := hxc.differentiable (by simp)
  set Q : ℝ := K * Real.exp (-κ * ‖v‖ ^ 2) with hQdef
  have hexp1 : Real.exp (-κ * ‖v‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖])
  have hQ0 : 0 ≤ Q := mul_nonneg hK (Real.exp_pos _).le
  have hQK : Q ≤ K := mul_le_of_le_one_right hK hexp1
  have hG' := hG R hR (w, v)
  have hψ0 : |ψ R (w, v)| ≤ Q := by
    have := norm_nonneg (gradient (fun x => ψ R (x, v)) w)
    have := norm_nonneg (gradient (fun u => ψ R (w, u)) v)
    have := abs_nonneg (Laplacian.laplacian (fun u => ψ R (w, u)) v)
    simp only at hG'
    linarith
  have hgx : ‖gradient (fun x => ψ R (x, v)) w‖ ≤ Q := by
    have := abs_nonneg (ψ R (w, v))
    have := norm_nonneg (gradient (fun u => ψ R (w, u)) v)
    have := abs_nonneg (Laplacian.laplacian (fun u => ψ R (w, u)) v)
    simp only at hG'
    linarith
  have hgv : ‖gradient (fun u => ψ R (w, u)) v‖ ≤ Q := by
    have := abs_nonneg (ψ R (w, v))
    have := norm_nonneg (gradient (fun x => ψ R (x, v)) w)
    have := abs_nonneg (Laplacian.laplacian (fun u => ψ R (w, u)) v)
    simp only at hG'
    linarith
  have hlg : |Laplacian.laplacian (fun u => ψ R (w, u)) v| ≤ Q := by
    have := abs_nonneg (ψ R (w, v))
    have := norm_nonneg (gradient (fun x => ψ R (x, v)) w)
    have := norm_nonneg (gradient (fun u => ψ R (w, u)) v)
    simp only at hG'
    linarith
  -- the cut-off value at `v`
  have hcut0 : 0 ≤ χ (R⁻¹ • v) := (hχ01 _).1
  have hcut1 : χ (R⁻¹ • v) ≤ 1 := (hχ01 _).2
  -- x-part
  have hX : gradient (fun x => χ (R⁻¹ • v) * ψ R (x, v)) w =
      χ (R⁻¹ • v) • gradient (fun x => ψ R (x, v)) w :=
    dd_gradient_const_mul _ _ hxd w
  have ht1 : |inner ℝ v (gradient (fun x => χ (R⁻¹ • v) * ψ R (x, v)) w)| ≤ ‖v‖ * Q := by
    rw [hX]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hcut0]
    have : χ (R⁻¹ • v) * ‖gradient (fun x => ψ R (x, v)) w‖ ≤ 1 * Q :=
      mul_le_mul hcut1 hgx (norm_nonneg _) zero_le_one
    nlinarith [norm_nonneg v]
  -- v-gradient
  have hV : gradient (fun u => χ (R⁻¹ • u) * ψ R (w, u)) v =
      χ (R⁻¹ • v) • gradient (fun u => ψ R (w, u)) v + ψ R (w, v) • gradient (fun u => χ (R⁻¹ • u)) v :=
    dd_gradient_mul hfd hgd v
  have hgradf : ‖gradient (fun u => χ (R⁻¹ • u)) v‖ ≤ C1 :=
    dd_scale_gradient_bound hχ hC1 hb1 hR v
  have ht2 : ‖gradient (fun u => χ (R⁻¹ • u) * ψ R (w, u)) v‖ ≤ Q + Q * C1 := by
    rw [hV]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hcut0, Real.norm_eq_abs]
    have a1 : χ (R⁻¹ • v) * ‖gradient (fun u => ψ R (w, u)) v‖ ≤ 1 * Q :=
      mul_le_mul hcut1 hgv (norm_nonneg _) zero_le_one
    have a2 : |ψ R (w, v)| * ‖gradient (fun u => χ (R⁻¹ • u)) v‖ ≤ Q * C1 :=
      mul_le_mul hψ0 hgradf (norm_nonneg _) hQ0
    linarith
  have ht2' : |inner ℝ E (gradient (fun u => χ (R⁻¹ • u) * ψ R (w, u)) v)| ≤ M * (Q + Q * C1) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul hE ht2 (norm_nonneg _) hM
  -- Laplacian
  have hLap : Laplacian.laplacian (fun u => χ (R⁻¹ • u) * ψ R (w, u)) v =
      χ (R⁻¹ • v) * Laplacian.laplacian (fun u => ψ R (w, u)) v
        + ψ R (w, v) * Laplacian.laplacian (fun u => χ (R⁻¹ • u)) v
        + 2 * ∑ i : Fin (Module.finrank ℝ Pos),
            fderiv ℝ (fun u => χ (R⁻¹ • u)) v (stdOrthonormalBasis ℝ Pos i)
              * fderiv ℝ (fun u => ψ R (w, u)) v (stdOrthonormalBasis ℝ Pos i) :=
    dd_laplacian_mul hf hgc v
  have hlapf : |Laplacian.laplacian (fun u => χ (R⁻¹ • u)) v| ≤ ∑ i, C2 i :=
    dd_scale_lap_bound hχ hC2 hC20 hR v
  have hDf : ∀ i : Fin (Module.finrank ℝ Pos),
      |fderiv ℝ (fun u => χ (R⁻¹ • u)) v (stdOrthonormalBasis ℝ Pos i)| ≤ C1 := by
    intro i
    refine (dd_fderiv_apply_le_gradient _ _ _).trans ?_
    rw [std_norm_one i, mul_one]; exact hgradf
  have hDg : ∀ i : Fin (Module.finrank ℝ Pos),
      |fderiv ℝ (fun u => ψ R (w, u)) v (stdOrthonormalBasis ℝ Pos i)| ≤ Q := by
    intro i
    refine (dd_fderiv_apply_le_gradient _ _ _).trans ?_
    rw [std_norm_one i, mul_one]; exact hgv
  have hsum : |∑ i : Fin (Module.finrank ℝ Pos),
      fderiv ℝ (fun u => χ (R⁻¹ • u)) v (stdOrthonormalBasis ℝ Pos i)
        * fderiv ℝ (fun u => ψ R (w, u)) v (stdOrthonormalBasis ℝ Pos i)|
      ≤ (Module.finrank ℝ Pos : ℝ) * (C1 * Q) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin (Module.finrank ℝ Pos),
        |fderiv ℝ (fun u => χ (R⁻¹ • u)) v (stdOrthonormalBasis ℝ Pos i)
          * fderiv ℝ (fun u => ψ R (w, u)) v (stdOrthonormalBasis ℝ Pos i)| ≤ C1 * Q := by
      intro i
      rw [abs_mul]
      exact mul_le_mul (hDf i) (hDg i) (abs_nonneg _) hC1
    refine (Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have ht3 : |Laplacian.laplacian (fun u => χ (R⁻¹ • u) * ψ R (w, u)) v|
      ≤ Q + Q * ∑ i, C2 i + 2 * ((Module.finrank ℝ Pos : ℝ) * (C1 * Q)) := by
    rw [hLap]
    refine (abs_add_three _ _ _).trans ?_
    have b1 : |χ (R⁻¹ • v) * Laplacian.laplacian (fun u => ψ R (w, u)) v| ≤ Q := by
      rw [abs_mul, abs_of_nonneg hcut0]
      exact (mul_le_mul hcut1 hlg (abs_nonneg _) zero_le_one).trans_eq (one_mul Q)
    have b2 : |ψ R (w, v) * Laplacian.laplacian (fun u => χ (R⁻¹ • u)) v| ≤ Q * ∑ i, C2 i := by
      rw [abs_mul]
      exact mul_le_mul hψ0 hlapf (abs_nonneg _) hQ0
    have b3 : |2 * ∑ i : Fin (Module.finrank ℝ Pos),
        fderiv ℝ (fun u => χ (R⁻¹ • u)) v (stdOrthonormalBasis ℝ Pos i)
          * fderiv ℝ (fun u => ψ R (w, u)) v (stdOrthonormalBasis ℝ Pos i)|
        ≤ 2 * ((Module.finrank ℝ Pos : ℝ) * (C1 * Q)) := by
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    linarith
  have ht3' : |s * Laplacian.laplacian (fun u => χ (R⁻¹ • u) * ψ R (w, u)) v|
      ≤ S * (Q + Q * ∑ i, C2 i + 2 * ((Module.finrank ℝ Pos : ℝ) * (C1 * Q))) := by
    rw [abs_mul]
    exact mul_le_mul hs ht3 (abs_nonneg _) hS
  have hQr : Q * ‖v‖ ≤ K * (2 + 1 / κ) := by
    have hg := dd_gauss_bdd hκ ‖v‖
    rw [abs_of_nonneg (norm_nonneg v)] at hg
    have hpos : 0 ≤ Real.exp (-κ * ‖v‖ ^ 2) := (Real.exp_pos _).le
    have hr : ‖v‖ * Real.exp (-κ * ‖v‖ ^ 2) ≤ (1 + ‖v‖) * Real.exp (-κ * ‖v‖ ^ 2) := by
      nlinarith
    calc Q * ‖v‖ = K * (‖v‖ * Real.exp (-κ * ‖v‖ ^ 2)) := by rw [hQdef]; ring
      _ ≤ K * ((1 + ‖v‖) * Real.exp (-κ * ‖v‖ ^ 2)) := mul_le_mul_of_nonneg_left hr hK
      _ ≤ K * (2 + 1 / κ) := mul_le_mul_of_nonneg_left hg hK
  have hfin : Q * ‖v‖ + Q * (M * (1 + C1) + S * (1 + ∑ i, C2 i + 2 * (Module.finrank ℝ Pos : ℝ) * C1))
      = ‖v‖ * Q + M * (Q + Q * C1) + S * (Q + Q * ∑ i, C2 i + 2 * ((Module.finrank ℝ Pos : ℝ) * (C1 * Q))) := by
    ring
  calc |inner ℝ v (gradient (fun x => χ (R⁻¹ • v) * ψ R (x, v)) w)
        + inner ℝ E (gradient (fun u => χ (R⁻¹ • u) * ψ R (w, u)) v)
        + s * Laplacian.laplacian (fun u => χ (R⁻¹ • u) * ψ R (w, u)) v|
      ≤ |inner ℝ v (gradient (fun x => χ (R⁻¹ • v) * ψ R (x, v)) w)|
        + |inner ℝ E (gradient (fun u => χ (R⁻¹ • u) * ψ R (w, u)) v)|
        + |s * Laplacian.laplacian (fun u => χ (R⁻¹ • u) * ψ R (w, u)) v| := abs_add_three _ _ _
    _ ≤ ‖v‖ * Q + M * (Q + Q * C1) + S * (Q + Q * ∑ i, C2 i + 2 * ((Module.finrank ℝ Pos : ℝ) * (C1 * Q))) :=
        add_le_add (add_le_add ht1 ht2') ht3'
    _ = Q * ‖v‖ + Q * (M * (1 + C1) + S * (1 + ∑ i, C2 i + 2 * (Module.finrank ℝ Pos : ℝ) * C1)) := hfin.symm
    _ ≤ K * (2 + 1 / κ) + K * (M * (1 + C1) + S * (1 + ∑ i, C2 i + 2 * (Module.finrank ℝ Pos : ℝ) * C1)) :=
        add_le_add hQr (mul_le_mul_of_nonneg_right hQK hA0)
/-- The `x`-cut-off `A_R(z.1) ψ(z)` satisfies the uniform Gaussian hypothesis with constant `(1+C1)K`. -/
theorem dd_xfam_hG {A : ℝ → Pos → ℝ} {C1 : ℝ} (hC1 : 0 ≤ C1)
    (hA : ∀ R : ℝ, 1 ≤ R → ContDiff ℝ (⊤ : ℕ∞) (A R))
    (hA1 : ∀ R : ℝ, 1 ≤ R → ∀ x, |A R x| ≤ 1)
    (hAg : ∀ R : ℝ, 1 ≤ R → ∀ x, ‖gradient (A R) x‖ ≤ C1)
    {ψ : Phase → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {K κ : ℝ} (hK : 0 ≤ K)
    (hG : ∀ z : Phase, |ψ z| + ‖gradient (fun x => ψ (x, z.2)) z.1‖
      + ‖gradient (fun v => ψ (z.1, v)) z.2‖
      + |Laplacian.laplacian (fun v => ψ (z.1, v)) z.2| ≤ K * Real.exp (-κ * ‖z.2‖ ^ 2)) :
    ∀ R : ℝ, 1 ≤ R → ∀ z : Phase,
      |A R z.1 * ψ z| + ‖gradient (fun x => A R x * ψ (x, z.2)) z.1‖
      + ‖gradient (fun v => A R z.1 * ψ (z.1, v)) z.2‖
      + |Laplacian.laplacian (fun v => A R z.1 * ψ (z.1, v)) z.2|
      ≤ (1 + C1) * (K * Real.exp (-κ * ‖z.2‖ ^ 2)) := by
  intro R hR z
  rcases z with ⟨w, v⟩
  dsimp only
  have hax : Differentiable ℝ (A R) := (hA R hR).differentiable (by simp)
  have hgx : Differentiable ℝ (fun x : Pos => ψ (x, v)) :=
    (hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hgc : ContDiff ℝ (⊤ : ℕ∞) (fun u : Pos => ψ (w, u)) :=
    hψ.comp (contDiff_const.prodMk contDiff_id)
  have hgv2 : ContDiffAt ℝ 2 (fun u : Pos => ψ (w, u)) v :=
    hgc.contDiffAt.of_le (by simp)
  have hG' := hG (w, v)
  dsimp only at hG'
  have h1 : |A R w| ≤ 1 := hA1 R hR w
  have hC1x : ‖gradient (A R) w‖ ≤ C1 := hAg R hR w
  have hdx : gradient (fun x => A R x * ψ (x, v)) w
      = A R w • gradient (fun x => ψ (x, v)) w + ψ (w, v) • gradient (A R) w :=
    dd_gradient_mul hax hgx w
  have hdv : gradient (fun u => A R w * ψ (w, u)) v
      = A R w • gradient (fun u => ψ (w, u)) v :=
    dd_gradient_const_mul (A R w) (fun u => ψ (w, u)) (hgc.differentiable (by simp)) v
  have hL : Laplacian.laplacian (fun u => A R w * ψ (w, u)) v
      = A R w * Laplacian.laplacian (fun u => ψ (w, u)) v :=
    InnerProductSpace.laplacian_smul (𝕜 := ℝ) (A R w) hgv2
  have hT1 : |A R w * ψ (w, v)| ≤ |ψ (w, v)| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1
  have hT2 : ‖gradient (fun x => A R x * ψ (x, v)) w‖
      ≤ ‖gradient (fun x => ψ (x, v)) w‖ + C1 * |ψ (w, v)| := by
    rw [hdx]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    simp only [Real.norm_eq_abs]
    have a1 : |A R w| * ‖gradient (fun x => ψ (x, v)) w‖ ≤ ‖gradient (fun x => ψ (x, v)) w‖ :=
      mul_le_of_le_one_left (norm_nonneg _) h1
    have a2 : |ψ (w, v)| * ‖gradient (A R) w‖ ≤ C1 * |ψ (w, v)| := by
      nlinarith [abs_nonneg (ψ (w, v)), norm_nonneg (gradient (A R) w)]
    linarith
  have hT3 : ‖gradient (fun u => A R w * ψ (w, u)) v‖ ≤ ‖gradient (fun u => ψ (w, u)) v‖ := by
    rw [hdv, norm_smul]
    simp only [Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have hT4 : |Laplacian.laplacian (fun u => A R w * ψ (w, u)) v|
      ≤ |Laplacian.laplacian (fun u => ψ (w, u)) v| := by
    rw [hL, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  have hS : 0 ≤ ‖gradient (fun x => ψ (x, v)) w‖ + ‖gradient (fun u => ψ (w, u)) v‖
      + |Laplacian.laplacian (fun u => ψ (w, u)) v| := by positivity
  have hsum : |A R w * ψ (w, v)| + ‖gradient (fun x => A R x * ψ (x, v)) w‖
      + ‖gradient (fun u => A R w * ψ (w, u)) v‖
      + |Laplacian.laplacian (fun u => A R w * ψ (w, u)) v|
      ≤ (1 + C1) * (|ψ (w, v)| + ‖gradient (fun x => ψ (x, v)) w‖
        + ‖gradient (fun u => ψ (w, u)) v‖ + |Laplacian.laplacian (fun u => ψ (w, u)) v|) := by
    nlinarith [mul_nonneg hC1 hS, mul_nonneg hC1 (abs_nonneg (ψ (w, v))), norm_nonneg (gradient (fun x => ψ (x, v)) w), norm_nonneg (gradient (fun u => ψ (w, u)) v), abs_nonneg (Laplacian.laplacian (fun u => ψ (w, u)) v)]
  calc _ ≤ (1 + C1) * (|ψ (w, v)| + ‖gradient (fun x => ψ (x, v)) w‖
        + ‖gradient (fun u => ψ (w, u)) v‖ + |Laplacian.laplacian (fun u => ψ (w, u)) v|) := hsum
    _ ≤ (1 + C1) * (K * Real.exp (-κ * ‖v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hG' (by linarith)


/-- The `x`-cut-off factor: the dilated bump in `x` on the whole space, the constant `1` on the torus. -/
noncomputable def dd_xcut (I : Interaction) (χ : Pos → ℝ) (R : ℝ) (x : Pos) : ℝ :=
  if I.geom = Geometry.whole then χ (R⁻¹ • x) else 1

theorem dd_xcut_whole {I : Interaction} {χ : Pos → ℝ} {R : ℝ} (hw : I.geom = Geometry.whole)
    (x : Pos) : dd_xcut I χ R x = χ (R⁻¹ • x) := by
  simp [dd_xcut, hw]

theorem dd_xcut_torus {I : Interaction} {χ : Pos → ℝ} {R : ℝ} (hw : I.geom ≠ Geometry.whole)
    (x : Pos) : dd_xcut I χ R x = 1 := by
  simp [dd_xcut, hw]

theorem dd_xcut_contDiff (I : Interaction) {χ : Pos → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (dd_xcut I χ R) := by
  by_cases hw : I.geom = Geometry.whole
  · have h : dd_xcut I χ R = fun x => χ (R⁻¹ • x) := funext (dd_xcut_whole hw)
    rw [h]; exact hχ.comp (contDiff_id.const_smul R⁻¹)
  · have h : dd_xcut I χ R = fun _ => 1 := funext (dd_xcut_torus hw)
    rw [h]; exact contDiff_const

theorem dd_xcut_abs_le (I : Interaction) {χ : Pos → ℝ} (hχ01 : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1)
    (R : ℝ) (x : Pos) : |dd_xcut I χ R x| ≤ 1 := by
  by_cases hw : I.geom = Geometry.whole
  · rw [dd_xcut_whole hw, abs_le]
    exact ⟨by linarith [(hχ01 (R⁻¹ • x)).1], (hχ01 (R⁻¹ • x)).2⟩
  · rw [dd_xcut_torus hw]; simp

theorem dd_xcut_grad_le (I : Interaction) {χ : Pos → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {C1 : ℝ} (hC1 : 0 ≤ C1) (hb : ∀ u : Pos, ‖fderiv ℝ χ u‖ ≤ C1) {R : ℝ} (hR : 1 ≤ R)
    (x : Pos) : ‖gradient (dd_xcut I χ R) x‖ ≤ C1 := by
  by_cases hw : I.geom = Geometry.whole
  · have h : dd_xcut I χ R = fun x => χ (R⁻¹ • x) := funext (dd_xcut_whole hw)
    rw [h]; exact dd_scale_gradient_bound hχ hC1 hb hR x
  · have h : dd_xcut I χ R = fun _ => 1 := funext (dd_xcut_torus hw)
    rw [h]; simp [gradient, hC1]

theorem dd_cut_v_one {χ : Pos → ℝ} {a : ℝ} (hχone : ∀ v, ‖v‖ ≤ a → χ v = 1) {R : ℝ}
    (hR : 0 < R) (v : Pos) (hv : ‖v‖ < R * a) : χ (R⁻¹ • v) = 1 := by
  apply hχone
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_iff₀ hR]
  linarith

theorem dd_cut_v_zero {χ : Pos → ℝ} {b : ℝ} (hχzero : ∀ v, b ≤ ‖v‖ → χ v = 0) {R : ℝ}
    (hR : 0 < R) (v : Pos) (hv : R * b < ‖v‖) : χ (R⁻¹ • v) = 0 := by
  apply hχzero
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), le_inv_mul_iff₀ hR]
  linarith

theorem dd_xcut_one {I : Interaction} {χ : Pos → ℝ} {a : ℝ}
    (hχone : ∀ v, ‖v‖ ≤ a → χ v = 1) {R : ℝ} (hR : 0 < R) (x : Pos) (hx : ‖x‖ < R * a) :
    dd_xcut I χ R x = 1 := by
  by_cases hw : I.geom = Geometry.whole
  · rw [dd_xcut_whole hw]; exact dd_cut_v_one hχone hR x hx
  · exact dd_xcut_torus hw x

theorem dd_xcut_zero {I : Interaction} {χ : Pos → ℝ} {b : ℝ}
    (hχzero : ∀ v, b ≤ ‖v‖ → χ v = 0) {R : ℝ} (hR : 0 < R) (hw : I.geom = Geometry.whole)
    (x : Pos) (hx : R * b < ‖x‖) : dd_xcut I χ R x = 0 := by
  rw [dd_xcut_whole hw]; exact dd_cut_v_zero hχzero hR x hx

/-- The cut-off test `χ(R⁻¹ v) · A_R(x) · ψ(z)` at `R = n+1`. -/
noncomputable def dd_cutφ (I : Interaction) (χ : Pos → ℝ) (ψ : Phase → ℝ) (n : ℕ) (w : Phase) : ℝ :=
  χ (((n : ℝ) + 1)⁻¹ • w.2) * (dd_xcut I χ ((n : ℝ) + 1) w.1 * ψ w)

theorem dd_cutφ_contDiff (I : Interaction) {χ : Pos → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {ψ : Phase → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (dd_cutφ I χ ψ n) := by
  unfold dd_cutφ
  exact (hχ.comp (contDiff_snd.const_smul (((n : ℝ) + 1)⁻¹))).mul
    (((dd_xcut_contDiff I hχ _).comp contDiff_fst).mul hψ)

theorem dd_cutφ_abs_le (I : Interaction) {χ : Pos → ℝ} (hχ01 : ∀ v, 0 ≤ χ v ∧ χ v ≤ 1)
    (ψ : Phase → ℝ) (n : ℕ) (z : Phase) : |dd_cutφ I χ ψ n z| ≤ |ψ z| := by
  unfold dd_cutφ
  rw [abs_mul, abs_mul]
  have h1 : |χ (((n : ℝ) + 1)⁻¹ • z.2)| ≤ 1 :=
    abs_le.2 ⟨by linarith [(hχ01 (((n : ℝ) + 1)⁻¹ • z.2)).1], (hχ01 _).2⟩
  have h2 := dd_xcut_abs_le I hχ01 ((n : ℝ) + 1) z.1
  calc |χ (((n : ℝ) + 1)⁻¹ • z.2)| * (|dd_xcut I χ ((n : ℝ) + 1) z.1| * |ψ z|)
      ≤ 1 * (1 * |ψ z|) :=
        mul_le_mul h1 (mul_le_mul h2 le_rfl (abs_nonneg _) zero_le_one) (by positivity) zero_le_one
    _ = |ψ z| := by ring

/-- Near a fixed phase point, for large `n` the cut-off test equals `ψ`. -/
theorem dd_cut_eventually {I : Interaction} {χ : Pos → ℝ} {a : ℝ} (ha : 0 < a)
    (hχone : ∀ v, ‖v‖ ≤ a → χ v = 1) (ψ : Phase → ℝ) (z : Phase) :
    ∀ᶠ n : ℕ in atTop, dd_cutφ I χ ψ n =ᶠ[𝓝 z] ψ := by
  filter_upwards [dd_eventually_radius ha ‖z.1‖, dd_eventually_radius ha ‖z.2‖] with n h1 h2
  have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hw : ∀ᶠ w in 𝓝 z, ‖w.1‖ < ((n : ℝ) + 1) * a ∧ ‖w.2‖ < ((n : ℝ) + 1) * a :=
    (((continuous_norm.comp continuous_fst).tendsto z).eventually (gt_mem_nhds h1)).and
      (((continuous_norm.comp continuous_snd).tendsto z).eventually (gt_mem_nhds h2))
  filter_upwards [hw] with w hw'
  unfold dd_cutφ
  rw [dd_cut_v_one hχone hR w.2 hw'.2, dd_xcut_one hχone hR w.1 hw'.1, one_mul, one_mul]

/-- The drift-diffusion operator at a point only depends on the test function near that point. -/
theorem dd_pdeOp_eventually (I : Interaction) (Ef : Pos → Pos) {Φ1 Φ2 : Phase → ℝ} {z : Phase}
    (h : Φ1 =ᶠ[𝓝 z] Φ2) : pdeOp I Ef Φ1 z = pdeOp I Ef Φ2 z := by
  have hx : Tendsto (fun x : Pos => (x, z.2)) (𝓝 z.1) (𝓝 z) := by
    have hc : Continuous (fun x : Pos => (x, z.2)) := continuous_id.prodMk continuous_const
    simpa using hc.tendsto z.1
  have hv : Tendsto (fun v : Pos => (z.1, v)) (𝓝 z.2) (𝓝 z) := by
    have hc : Continuous (fun v : Pos => (z.1, v)) := continuous_const.prodMk continuous_id
    simpa using hc.tendsto z.2
  have hxe : (fun x => Φ1 (x, z.2)) =ᶠ[𝓝 z.1] (fun x => Φ2 (x, z.2)) := hx.eventually h
  have hve : (fun v => Φ1 (z.1, v)) =ᶠ[𝓝 z.2] (fun v => Φ2 (z.1, v)) := hv.eventually h
  have g1 : gradient (fun x => Φ1 (x, z.2)) z.1 = gradient (fun x => Φ2 (x, z.2)) z.1 := by
    unfold gradient; rw [hxe.fderiv_eq]
  have g2 : gradient (fun v => Φ1 (z.1, v)) z.2 = gradient (fun v => Φ2 (z.1, v)) z.2 := by
    unfold gradient; rw [hve.fderiv_eq]
  have l2 : Laplacian.laplacian (fun v => Φ1 (z.1, v)) z.2
      = Laplacian.laplacian (fun v => Φ2 (z.1, v)) z.2 :=
    (InnerProductSpace.laplacian_congr_nhds hve).self_of_nhds
  unfold pdeOp
  rw [g1, g2, l2]

/-- **Stage (1), x-cut-off version.** The fixed-time weak identity for smooth periodic
Gaussian-decaying tests `ψ` (no compact support in `x` needed), with integrability of the time
integrand. -/
theorem dd_weak_fixed (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {f : ℝ → Measure Phase}
    {E : ℝ → Pos → Pos} (hf : IsLinSol I T fIn f E) {ψ : Phase → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hper : IsPeriodicPhase I.geom ψ)
    {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ)
    (hG : ∀ z : Phase, |ψ z| + ‖gradient (fun x => ψ (x, z.2)) z.1‖
      + ‖gradient (fun v => ψ (z.1, v)) z.2‖
      + |Laplacian.laplacian (fun v => ψ (z.1, v)) z.2| ≤ K * Real.exp (-κ * ‖z.2‖ ^ 2))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (fun s => ∫ z, pdeOp I (E s) ψ z ∂(f s)) volume 0 t ∧
    ∫ z, ψ z ∂(f t) = ∫ z, ψ z ∂(initialMeasure fIn)
      + ∫ s in (0 : ℝ)..t, ∫ z, pdeOp I (E s) ψ z ∂(f s) := by
  obtain ⟨χ, a, b, ha, hab, hχ, hsupp, hχ01, hχone, hχzero⟩ := dd_bump_exists
  obtain ⟨C1, hC1, hb1⟩ := dd_fderiv_norm_bound hχ hsupp
  obtain ⟨M0, hM0⟩ := hf.bdd
  set M : ℝ := max M0 0 with hMdef
  have hM : 0 ≤ M := le_max_right _ _
  have hMb : ∀ s ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E s x‖ ≤ M :=
    fun s hs x => (hM0 s hs x).trans (le_max_left _ _)
  have hψK : ∀ z : Phase, |ψ z| ≤ K := by
    intro z
    have h := hG z
    have hexp : Real.exp (-κ * ‖z.2‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z.2‖])
    have : 0 ≤ ‖gradient (fun x => ψ (x, z.2)) z.1‖ := norm_nonneg _
    have : 0 ≤ ‖gradient (fun v => ψ (z.1, v)) z.2‖ := norm_nonneg _
    have : 0 ≤ |Laplacian.laplacian (fun v => ψ (z.1, v)) z.2| := abs_nonneg _
    nlinarith
  have hRn : ∀ n : ℕ, 1 ≤ (n : ℝ) + 1 := fun n => by
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  have hRnpos : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n => by
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  -- uniform hypotheses for the `x`-cut-off family `A_R(x) ψ(z)`
  have hΦG : ∀ R : ℝ, 1 ≤ R → ∀ z : Phase,
      |dd_xcut I χ R z.1 * ψ z| + ‖gradient (fun x => dd_xcut I χ R x * ψ (x, z.2)) z.1‖
      + ‖gradient (fun v => dd_xcut I χ R z.1 * ψ (z.1, v)) z.2‖
      + |Laplacian.laplacian (fun v => dd_xcut I χ R z.1 * ψ (z.1, v)) z.2|
      ≤ ((1 + C1) * K) * Real.exp (-κ * ‖z.2‖ ^ 2) :=
    fun R hR z => (dd_xfam_hG (A := dd_xcut I χ) hC1 (fun R _ => dd_xcut_contDiff I hχ R)
      (fun R _ x => dd_xcut_abs_le I hχ01 R x)
      (fun R hR' x => dd_xcut_grad_le I hχ hC1 hb1 hR' x) hψ hK hG R hR z).trans_eq
        (mul_assoc _ _ _).symm
  obtain ⟨B, hB⟩ := dd_cut_fam_bound hχ hsupp hχ01
    (ψ := fun R w => dd_xcut I χ R w.1 * ψ w)
    (fun R hR => ((dd_xcut_contDiff I hχ R).comp contDiff_fst).mul hψ)
    (mul_nonneg (by linarith) hK) hκ hΦG |I.σ| M (abs_nonneg _) hM
  -- the admissible cut-off tests
  have hcadm : ∀ n : ℕ, IsPhaseTest I.geom (dd_cutφ I χ ψ n) := by
    intro n
    refine ⟨dd_cutφ_contDiff I hχ hψ n, ?_, ?_, ?_⟩
    · intro z y hy
      by_cases hw : I.geom = Geometry.whole
      · have hy0 : y = 0 := by
          rw [hw] at hy; simpa [Geometry.periods] using hy
        subst hy0; simp
      · unfold dd_cutφ
        simp only [dd_xcut_torus hw, one_mul]
        rw [hper z y hy]
    · refine ⟨((n : ℝ) + 1) * b, fun z hz => ?_⟩
      unfold dd_cutφ
      rw [dd_cut_v_zero hχzero (hRnpos n) z.2 hz, zero_mul]
    · intro hwh
      refine ⟨((n : ℝ) + 1) * b, fun z hz => ?_⟩
      unfold dd_cutφ
      rw [dd_xcut_zero hχzero (hRnpos n) hwh z.1 hz, zero_mul, mul_zero]
  have hweak : ∀ n : ℕ, ∫ z, dd_cutφ I χ ψ n z ∂(f t) = ∫ z, dd_cutφ I χ ψ n z ∂(initialMeasure fIn)
      + ∫ s in (0 : ℝ)..t, ∫ z, pdeOp I (E s) (dd_cutφ I χ ψ n) z ∂(f s) :=
    fun n => (hf.weak _ (hcadm n) t ht).2
  have hint : ∀ n : ℕ, IntervalIntegrable
      (fun s => ∫ z, pdeOp I (E s) (dd_cutφ I χ ψ n) z ∂(f s)) volume 0 t :=
    fun n => (hf.weak _ (hcadm n) t ht).1
  have hIoc : ∀ s ∈ Set.uIoc (0 : ℝ) t, s ∈ Icc (0 : ℝ) T := by
    intro s hs
    rw [Set.uIoc_of_le ht.1] at hs
    exact ⟨hs.1.le, hs.2.trans ht.2⟩
  have hBd : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) T, ∀ z : Phase,
      ‖pdeOp I (E s) (dd_cutφ I χ ψ n) z‖ ≤ B := by
    intro n s hs z
    rw [Real.norm_eq_abs]
    exact hB ((n : ℝ) + 1) (hRn n) I.σ (E s z.1) le_rfl (hMb s hs z.1) z
  -- the z-integral limits
  have hgen : ∀ μ : Measure Phase, IsProbabilityMeasure μ →
      Tendsto (fun n : ℕ => ∫ z, dd_cutφ I χ ψ n z ∂μ) atTop (𝓝 (∫ z, ψ z ∂μ)) := by
    intro μ hμ
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (Eventually.of_forall fun n => (dd_cutφ_contDiff I hχ hψ n).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun z => ?_) (integrable_const K)
      (ae_of_all _ fun z => ?_)
    · rw [Real.norm_eq_abs]
      exact (dd_cutφ_abs_le I hχ01 ψ n z).trans (hψK z)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [dd_cut_eventually ha hχone ψ z] with n hn
      exact hn.self_of_nhds.symm
  have hL : Tendsto (fun n : ℕ => ∫ z, dd_cutφ I χ ψ n z ∂(f t)) atTop
      (𝓝 (∫ z, ψ z ∂(f t))) := hgen (f t) (hf.prob t ht)
  have hpI : IsProbabilityMeasure (initialMeasure fIn) := by
    rw [← hf.initial]
    exact hf.prob 0 ⟨le_rfl, NNReal.coe_nonneg T⟩
  have hI : Tendsto (fun n : ℕ => ∫ z, dd_cutφ I χ ψ n z ∂(initialMeasure fIn)) atTop
      (𝓝 (∫ z, ψ z ∂(initialMeasure fIn))) := hgen _ hpI
  -- the time integrand: pointwise limits and bounds
  have hpt : ∀ s ∈ Icc (0 : ℝ) T, Tendsto (fun n : ℕ => ∫ z, pdeOp I (E s) (dd_cutφ I χ ψ n) z ∂(f s))
      atTop (𝓝 (∫ z, pdeOp I (E s) ψ z ∂(f s))) := by
    intro s hsI
    haveI := hf.prob s hsI
    have hEm : Measurable (fun z : Phase => E s z.1) :=
      hf.borel.comp (measurable_const.prodMk measurable_fst)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun n => (dd_pdeOp_meas I hEm (dd_cutφ_contDiff I hχ hψ n)).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun z => hBd n s hsI z)
      (integrable_const B)
      (ae_of_all _ fun z => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [dd_cut_eventually ha hχone ψ z] with n hn
    exact (dd_pdeOp_eventually I (E s) hn).symm
  have hBlim : ∀ s ∈ Icc (0 : ℝ) T, ∀ z : Phase, ‖pdeOp I (E s) ψ z‖ ≤ B := by
    intro s hsI z
    have hcont : Tendsto (fun n : ℕ => ‖pdeOp I (E s) (dd_cutφ I χ ψ n) z‖) atTop
        (𝓝 ‖pdeOp I (E s) ψ z‖) := by
      refine Tendsto.norm ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [dd_cut_eventually ha hχone ψ z] with n hn
      exact (dd_pdeOp_eventually I (E s) hn).symm
    exact le_of_tendsto hcont (Eventually.of_forall fun n => hBd n s hsI z)
  have hlim_int : IntervalIntegrable (fun s => ∫ z, pdeOp I (E s) ψ z ∂(f s)) volume 0 t := by
    rw [intervalIntegrable_iff]
    haveI : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) t)) :=
      ⟨by rw [Measure.restrict_apply_univ, Set.uIoc_of_le ht.1]; exact measure_Ioc_lt_top⟩
    have hmeas : AEStronglyMeasurable (fun s => ∫ z, pdeOp I (E s) ψ z ∂(f s))
        (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
      refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
        (f := fun n s => ∫ z, pdeOp I (E s) (dd_cutφ I χ ψ n) z ∂(f s))
        (fun n => by rw [Set.uIoc_of_le ht.1]; exact (hint n).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => ?_
      exact hpt s (hIoc s hs)
    refine Integrable.mono' (integrable_const B) hmeas ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs => ?_
    have hsI := hIoc s hs
    haveI := hf.prob s hsI
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun z => hBlim s hsI z)).trans ?_
    simp
  have hT : Tendsto (fun n : ℕ => ∫ s in (0 : ℝ)..t, ∫ z, pdeOp I (E s) (dd_cutφ I χ ψ n) z ∂(f s))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, ∫ z, pdeOp I (E s) ψ z ∂(f s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun n => by
        rw [Set.uIoc_of_le ht.1]; exact (hint n).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun s hs => ?_)
      intervalIntegrable_const (ae_of_all _ fun s hs => ?_)
    · have hsI := hIoc s hs
      haveI := hf.prob s hsI
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun z => hBd n s hsI z)).trans ?_
      simp
    · exact hpt s (hIoc s hs)
  have hsum := hI.add hT
  exact ⟨hlim_int, tendsto_nhds_unique hL (hsum.congr fun n => (hweak n).symm)⟩

/-- Difference of the fixed-time weak identity at two times `a, b ∈ [0,T]` for a smooth
periodic Gaussian-decaying test `ψ`. -/
theorem dd_weak_diff (I : Interaction) {T : ℝ≥0} {fIn : Phase → ℝ} {f : ℝ → Measure Phase}
    {E : ℝ → Pos → Pos} (hf : IsLinSol I T fIn f E) {ψ : Phase → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hper : IsPeriodicPhase I.geom ψ)
    {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 < κ)
    (hG : ∀ z : Phase, |ψ z| + ‖gradient (fun x => ψ (x, z.2)) z.1‖
      + ‖gradient (fun v => ψ (z.1, v)) z.2‖
      + |Laplacian.laplacian (fun v => ψ (z.1, v)) z.2| ≤ K * Real.exp (-κ * ‖z.2‖ ^ 2))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    ∫ z, ψ z ∂(f b) - ∫ z, ψ z ∂(f a)
      = ∫ s in a..b, ∫ z, pdeOp I (E s) ψ z ∂(f s) := by
  have hb' := dd_weak_fixed I hf hψ hper hK hκ hG hb
  have ha' := dd_weak_fixed I hf hψ hper hK hκ hG ha
  have h1 := intervalIntegral.integral_interval_sub_left hb'.1 ha'.1
  rw [hb'.2, ha'.2, ← h1]
  ring


theorem dd_pdeOp_split (I : Interaction) (E : Pos → Pos) (φ : Phase → ℝ) (z : Phase) :
    pdeOp I E φ z = pdeOp I (fun _ => 0) φ z
      + inner ℝ (E z.1) (gradient (fun v => φ (z.1, v)) z.2) := by
  unfold pdeOp
  simp only [inner_zero_left, zero_add]
  ring

/-- Uniform bound of the free generator `κ_τ` and of `∇_v P_τ G` for `τ ∈ [0,1]`. -/
theorem dd_kap_bound (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G) :
    ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : Phase,
      |pdeOp I (fun _ => 0) (Pfree I.σ τ G) z|
        + ‖gradient (fun v => Pfree I.σ τ G (z.1, v)) z.2‖ ≤ K0 := by
  obtain ⟨C, c, hc, hb⟩ := pfree_gauss_bound I hG
  have hσ : 0 < I.σ := I.σ_pos
  have hAC : 0 ≤ |C| := abs_nonneg _
  have hc1 : 0 ≤ 2 + 1 / c := by positivity
  refine ⟨|C| * (2 + 1 / c) + I.σ * |C| + |C|, by positivity, fun τ hτ z => ?_⟩
  have hA := hb τ hτ z
  set e := Real.exp (-c * ‖z.2‖ ^ 2) with he_def
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z.2‖])
  have hgauss := dd_gauss_bdd hc ‖z.2‖
  rw [abs_of_nonneg (norm_nonneg _)] at hgauss
  have hz1 : ‖z.2‖ * e ≤ 2 + 1 / c := by nlinarith
  have hpx := norm_nonneg (gradient (fun x => Pfree I.σ τ G (x, z.2)) z.1)
  have hpv := norm_nonneg (gradient (fun v => Pfree I.σ τ G (z.1, v)) z.2)
  have hpl := abs_nonneg (Laplacian.laplacian (fun v => Pfree I.σ τ G (z.1, v)) z.2)
  have hpp := abs_nonneg (Pfree I.σ τ G z)
  have hx : ‖gradient (fun x => Pfree I.σ τ G (x, z.2)) z.1‖ ≤ C * e := by linarith
  have hv : ‖gradient (fun v => Pfree I.σ τ G (z.1, v)) z.2‖ ≤ C * e := by linarith
  have hl : |Laplacian.laplacian (fun v => Pfree I.σ τ G (z.1, v)) z.2| ≤ C * e := by linarith
  have hCe : C * e ≤ |C| := by
    have : C * e ≤ |C| * e := mul_le_mul_of_nonneg_right (le_abs_self C) he0
    nlinarith
  have hκ : |pdeOp I (fun _ => 0) (Pfree I.σ τ G) z|
      ≤ ‖z.2‖ * ‖gradient (fun x => Pfree I.σ τ G (x, z.2)) z.1‖
        + I.σ * |Laplacian.laplacian (fun v => Pfree I.σ τ G (z.1, v)) z.2| := by
    unfold pdeOp
    simp only [inner_zero_left, add_zero]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hσ]
    have h1 : |inner ℝ z.2 (gradient (fun x => Pfree I.σ τ G (x, z.2)) z.1)|
        ≤ ‖z.2‖ * ‖gradient (fun x => Pfree I.σ τ G (x, z.2)) z.1‖ :=
      abs_real_inner_le_norm _ _
    linarith
  have hzC : ‖z.2‖ * ‖gradient (fun x => Pfree I.σ τ G (x, z.2)) z.1‖ ≤ |C| * (2 + 1 / c) := by
    have h1 : ‖z.2‖ * ‖gradient (fun x => Pfree I.σ τ G (x, z.2)) z.1‖ ≤ ‖z.2‖ * (C * e) :=
      mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    have h2 : ‖z.2‖ * (C * e) ≤ |C| * (2 + 1 / c) := by
      have : ‖z.2‖ * (C * e) ≤ ‖z.2‖ * (|C| * e) :=
        mul_le_mul_of_nonneg_left (by nlinarith [le_abs_self C]) (norm_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left hz1 hAC]
    linarith
  have hσl : I.σ * |Laplacian.laplacian (fun v => Pfree I.σ τ G (z.1, v)) z.2| ≤ I.σ * |C| :=
    mul_le_mul_of_nonneg_left (hl.trans hCe) hσ.le
  linarith

/-- Time continuity of `∇_v P_τ G` (for continuous bounded `G`). -/
theorem dd_e_continuousOn (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G) (z : Phase) :
    ContinuousOn (fun τ => gradient (fun v => Pfree I.σ τ G (z.1, v)) z.2) (Ioi 0) := by
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℝ, ∀ w : Phase, |G w| ≤ C0 := by
    obtain ⟨C, hC⟩ := (phaseSmooth_of_test hG).2 0
    exact ⟨C, fun w => by simpa using hC w⟩
  exact (Pfree_time_continuous I.σ_pos hG.1.continuous hC0 z).2


theorem dd_inner_grad {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (f : F → ℝ) (x ζ : F) : inner ℝ ζ (gradient f x) = fderiv ℝ f x ζ := by
  unfold gradient
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

theorem dd_fderiv_apply_const {φ : Phase → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (s t w : Phase) :
    fderiv ℝ (fun w' => fderiv ℝ φ w' s) w t = fderiv ℝ (fderiv ℝ φ) w t s := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) w :=
    ((hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) w
  have hfun : (fun w' => fderiv ℝ φ w' s) = (ContinuousLinearMap.apply ℝ ℝ s) ∘ (fderiv ℝ φ) := rfl
  rw [hfun, fderiv_comp w (ContinuousLinearMap.apply ℝ ℝ s).differentiableAt hd,
    ContinuousLinearMap.fderiv]
  simp

theorem dd_shear_inr (τ : ℝ) (b : Pos) :
    phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b)
      = τ • ContinuousLinearMap.inl ℝ Pos Pos b + ContinuousLinearMap.inr ℝ Pos Pos b := by
  ext <;> simp [phaseShear_apply]

theorem dd_integrable_phase {k : Phase → ℝ} (hk : Integrable k) {g : Phase → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ w, |g w| ≤ C) (T : Phase →L[ℝ] Phase) (z : Phase) :
    Integrable (fun q => k q * g (T z + q)) := by
  have hm : AEStronglyMeasurable (fun q : Phase => g (T z + q)) volume :=
    (hg.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have := Integrable.bdd_mul hk hm (c := C) (Eventually.of_forall fun q => by
    rw [Real.norm_eq_abs]; exact hC _)
  simpa [mul_comm] using this

theorem dd_phaseAvg_split4 {k : Phase → ℝ} (hk : Integrable k) (T : Phase →L[ℝ] Phase) (z : Phase)
    {g1 g2 g3 g4 : Phase → ℝ} (h1 : Continuous g1) (h2 : Continuous g2) (h3 : Continuous g3)
    (h4 : Continuous g4) {C1 C2 C3 C4 : ℝ} (b1 : ∀ w, |g1 w| ≤ C1) (b2 : ∀ w, |g2 w| ≤ C2)
    (b3 : ∀ w, |g3 w| ≤ C3) (b4 : ∀ w, |g4 w| ≤ C4) (a1 a2 a3 a4 : ℝ) :
    phaseAvg k T (fun w => a1 * g1 w + a2 * g2 w + a3 * g3 w + a4 * g4 w) z
      = a1 * phaseAvg k T g1 z + a2 * phaseAvg k T g2 z + a3 * phaseAvg k T g3 z
        + a4 * phaseAvg k T g4 z := by
  unfold phaseAvg
  have hsplit : ∀ q : Phase, k q • (a1 * g1 (T z + q) + a2 * g2 (T z + q) + a3 * g3 (T z + q)
      + a4 * g4 (T z + q)) = (a1 * (k q * g1 (T z + q)) + a2 * (k q * g2 (T z + q)))
        + (a3 * (k q * g3 (T z + q)) + a4 * (k q * g4 (T z + q))) := by
    intro q; simp only [smul_eq_mul]; ring
  simp_rw [hsplit]
  have i1 : Integrable (fun q => a1 * (k q * g1 (T z + q))) :=
    (dd_integrable_phase hk h1 b1 T z).const_mul a1
  have i2 : Integrable (fun q => a2 * (k q * g2 (T z + q))) :=
    (dd_integrable_phase hk h2 b2 T z).const_mul a2
  have i3 : Integrable (fun q => a3 * (k q * g3 (T z + q))) :=
    (dd_integrable_phase hk h3 b3 T z).const_mul a3
  have i4 : Integrable (fun q => a4 * (k q * g4 (T z + q))) :=
    (dd_integrable_phase hk h4 b4 T z).const_mul a4
  have I12 : Integrable (fun q => a1 * (k q * g1 (T z + q)) + a2 * (k q * g2 (T z + q))) :=
    i1.add i2
  have I34 : Integrable (fun q => a3 * (k q * g3 (T z + q)) + a4 * (k q * g4 (T z + q))) :=
    i3.add i4
  rw [integral_add I12 I34, integral_add i1 i2, integral_add i3 i4, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [smul_eq_mul]
  ring


theorem dd_bil_expand (D : Phase →L[ℝ] (Phase →L[ℝ] ℝ)) (τ : ℝ) (a b : Phase) :
    D (τ • a + b) (τ • a + b) = τ ^ 2 * D a a + τ * D a b + τ * D b a + D b b := by
  simp [map_add, map_smul, smul_eq_mul]
  ring

theorem dd_bil_le (D : Phase →L[ℝ] (Phase →L[ℝ] ℝ)) (u v : Phase) :
    |D u v| ≤ ‖D‖ * ‖u‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  calc ‖D u v‖ ≤ ‖D u‖ * ‖v‖ := (D u).le_opNorm v
    _ ≤ ‖D‖ * ‖u‖ * ‖v‖ := by
      have := D.le_opNorm u
      have := norm_nonneg v
      nlinarith [norm_nonneg u, norm_nonneg D]

theorem dd_second_bound {G : Phase → ℝ} (hGS : PhaseSmooth G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Phase, ‖fderiv ℝ (fderiv ℝ G) w‖ ≤ C := by
  obtain ⟨C, hC⟩ := hGS.2 2
  refine ⟨max C 0, le_max_right _ _, fun w => ?_⟩
  have h1 : ‖fderiv ℝ (fderiv ℝ G) w‖ = ‖iteratedFDeriv ℝ 2 G w‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  rw [h1]
  exact (hC w).trans (le_max_left _ _)

theorem dd_D2_cont {G : Phase → ℝ} (hGc : ContDiff ℝ (⊤ : ℕ∞) G) (u v : Phase) :
    Continuous (fun w => fderiv ℝ (fderiv ℝ G) w u v) := by
  have h2 : Continuous (fderiv ℝ (fderiv ℝ G)) :=
    (hGc.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuous_fderiv (by simp)
  exact (h2.clm_apply continuous_const).clm_apply continuous_const

theorem dd_D2_bound {G : Phase → ℝ} (hGS : PhaseSmooth G) (u v : Phase) :
    ∃ C : ℝ, ∀ w : Phase, |fderiv ℝ (fderiv ℝ G) w u v| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := dd_second_bound hGS
  exact ⟨C * ‖u‖ * ‖v‖, fun w => (dd_bil_le _ u v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC w) (norm_nonneg u)) (norm_nonneg v))⟩

theorem dd_grad_bound {G : Phase → ℝ} (hGS : PhaseSmooth G) (ζ : Pos) :
    ∃ C : ℝ, ∀ w : Phase, |fderiv ℝ G w (ContinuousLinearMap.inl ℝ Pos Pos ζ)| ≤ C := by
  obtain ⟨C, hC⟩ := phaseSmooth_fderiv_bound hGS
  refine ⟨C * ‖ContinuousLinearMap.inl ℝ Pos Pos ζ‖, fun w => ?_⟩
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ G w).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC w) (norm_nonneg _))

theorem dd_grad_cont {G : Phase → ℝ} (hGc : ContDiff ℝ (⊤ : ℕ∞) G) (ζ : Pos) :
    Continuous (fun w => fderiv ℝ G w (ContinuousLinearMap.inl ℝ Pos Pos ζ)) :=
  (hGc.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Expansion of the Laplacian in `v` of `P_τ G` for `τ > 0`, as a sum of free Gaussian averages
of fixed continuous functions (the shear contributes the powers of `τ`). -/
theorem dd_lap_expand (I : Interaction) {G : Phase → ℝ} (hGc : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGS : PhaseSmooth G) {τ : ℝ} (hτ : 0 < τ) (z : Phase) :
    Laplacian.laplacian (fun v => Pfree I.σ τ G (z.1, v)) z.2 =
      ∑ i : Fin (Module.finrank ℝ Pos),
        (τ ^ 2 * Pfree I.σ τ (fun w => fderiv ℝ (fderiv ℝ G) w
            (ContinuousLinearMap.inl ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
            (ContinuousLinearMap.inl ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))) z
          + τ * (Pfree I.σ τ (fun w => fderiv ℝ (fderiv ℝ G) w
              (ContinuousLinearMap.inl ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
              (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))) z
            + Pfree I.σ τ (fun w => fderiv ℝ (fderiv ℝ G) w
              (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
              (ContinuousLinearMap.inl ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))) z)
          + Pfree I.σ τ (fun w => fderiv ℝ (fderiv ℝ G) w
              (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
              (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))) z) := by
  have hσ : 0 < I.σ := I.σ_pos
  rw [Pfree_laplacian_v hσ hτ hGS z.1 z.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  set b := stdOrthonormalBasis ℝ Pos i with hb
  have hfun : (fun w => fderiv ℝ (fun w' => fderiv ℝ G w' (phaseShear τ
        (ContinuousLinearMap.inr ℝ Pos Pos b))) w (phaseShear τ (ContinuousLinearMap.inr ℝ Pos Pos b)))
      = fun w => τ ^ 2 * fderiv ℝ (fderiv ℝ G) w (ContinuousLinearMap.inl ℝ Pos Pos b)
            (ContinuousLinearMap.inl ℝ Pos Pos b)
          + τ * fderiv ℝ (fderiv ℝ G) w (ContinuousLinearMap.inl ℝ Pos Pos b)
              (ContinuousLinearMap.inr ℝ Pos Pos b)
          + τ * fderiv ℝ (fderiv ℝ G) w (ContinuousLinearMap.inr ℝ Pos Pos b)
              (ContinuousLinearMap.inl ℝ Pos Pos b)
          + 1 * fderiv ℝ (fderiv ℝ G) w (ContinuousLinearMap.inr ℝ Pos Pos b)
              (ContinuousLinearMap.inr ℝ Pos Pos b) := by
    funext w
    rw [dd_shear_inr, dd_fderiv_apply_const hGc]
    rw [dd_bil_expand]
    ring
  rw [hfun]
  obtain ⟨Ca, hCa⟩ := dd_D2_bound hGS (ContinuousLinearMap.inl ℝ Pos Pos b)
    (ContinuousLinearMap.inl ℝ Pos Pos b)
  obtain ⟨Cc, hCc⟩ := dd_D2_bound hGS (ContinuousLinearMap.inl ℝ Pos Pos b)
    (ContinuousLinearMap.inr ℝ Pos Pos b)
  obtain ⟨Cc', hCc'⟩ := dd_D2_bound hGS (ContinuousLinearMap.inr ℝ Pos Pos b)
    (ContinuousLinearMap.inl ℝ Pos Pos b)
  obtain ⟨Cd, hCd⟩ := dd_D2_bound hGS (ContinuousLinearMap.inr ℝ Pos Pos b)
    (ContinuousLinearMap.inr ℝ Pos Pos b)
  have hsp := dd_phaseAvg_split4 (gam_integrable_gen hσ hτ) (phaseShear τ) (z.1, z.2)
    (g1 := fun w => fderiv ℝ (fderiv ℝ G) w (ContinuousLinearMap.inl ℝ Pos Pos b)
        (ContinuousLinearMap.inl ℝ Pos Pos b))
    (g2 := fun w => fderiv ℝ (fderiv ℝ G) w (ContinuousLinearMap.inl ℝ Pos Pos b)
        (ContinuousLinearMap.inr ℝ Pos Pos b))
    (g3 := fun w => fderiv ℝ (fderiv ℝ G) w (ContinuousLinearMap.inr ℝ Pos Pos b)
        (ContinuousLinearMap.inl ℝ Pos Pos b))
    (g4 := fun w => fderiv ℝ (fderiv ℝ G) w (ContinuousLinearMap.inr ℝ Pos Pos b)
        (ContinuousLinearMap.inr ℝ Pos Pos b))
    (dd_D2_cont hGc _ _) (dd_D2_cont hGc _ _) (dd_D2_cont hGc _ _) (dd_D2_cont hGc _ _)
    hCa hCc hCc' hCd (τ ^ 2) τ τ 1
  simp only [Pfree_eq_phaseAvg I.σ_pos hτ, Prod.mk.eta]
  rw [hsp]
  ring


/-- The finite sum of free averages appearing in the Laplacian expansion of `P_τ G`. -/
noncomputable def dd_lapSum (I : Interaction) (G : Phase → ℝ) (τ : ℝ) (z : Phase) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ Pos),
    (τ ^ 2 * Pfree I.σ τ (fun w => fderiv ℝ (fderiv ℝ G) w
        (ContinuousLinearMap.inl ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
        (ContinuousLinearMap.inl ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))) z
      + τ * (Pfree I.σ τ (fun w => fderiv ℝ (fderiv ℝ G) w
          (ContinuousLinearMap.inl ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
          (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))) z
        + Pfree I.σ τ (fun w => fderiv ℝ (fderiv ℝ G) w
          (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
          (ContinuousLinearMap.inl ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))) z)
      + Pfree I.σ τ (fun w => fderiv ℝ (fderiv ℝ G) w
          (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
          (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))) z)

theorem dd_contOn_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ) (S : Set ℝ)
    (h : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun τ => ∑ i ∈ s, f i τ) S := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem dd_Pfree_zero (g : Phase → ℝ) (σ : ℝ) (z : Phase) : Pfree σ 0 g z = g z := by
  unfold Pfree; simp

/-- Formula for the free generator of `P_τ G` for `τ > 0`. -/
theorem dd_kap_formula (I : Interaction) {G : Phase → ℝ} (hGc : ContDiff ℝ (⊤ : ℕ∞) G)
    (hGS : PhaseSmooth G) {τ : ℝ} (hτ : 0 < τ) (z : Phase) :
    pdeOp I (fun _ => 0) (Pfree I.σ τ G) z
      = Pfree I.σ τ (fun w => fderiv ℝ G w (ContinuousLinearMap.inl ℝ Pos Pos z.2)) z
        + I.σ * dd_lapSum I G τ z := by
  have hσ : 0 < I.σ := I.σ_pos
  unfold pdeOp
  simp only [inner_zero_left, zero_add]
  rw [dd_inner_grad, Pfree_fderiv_x hσ hτ hGS z.1 z.2 z.2,
    dd_lap_expand I hGc hGS hτ z]
  simp only [dd_lapSum, Pfree_eq_phaseAvg hσ hτ, Prod.mk.eta, Finset.mul_sum, add_zero]

/-- Formula for the free generator of `G` itself (the case `τ = 0`). -/
theorem dd_kap_zero (I : Interaction) {G : Phase → ℝ} (hGc : ContDiff ℝ (⊤ : ℕ∞) G)
    (z : Phase) :
    pdeOp I (fun _ => 0) (Pfree I.σ 0 G) z
      = Pfree I.σ 0 (fun w => fderiv ℝ G w (ContinuousLinearMap.inl ℝ Pos Pos z.2)) z
        + I.σ * dd_lapSum I G 0 z := by
  unfold pdeOp
  simp only [inner_zero_left, zero_add, dd_Pfree_zero]
  rw [dd_inner_grad, dd_fderiv_slice_x hGc, dd_lap_slice hGc z.1 z.2]
  simp [dd_lapSum, dd_Pfree_zero, rightCompL_apply, Finset.mul_sum]

/-- Continuity of the drift-diffusion of `P_τ G` in `τ ∈ [0, ∞)`, at a fixed point. -/
theorem dd_kap_continuousOn (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G)
    (z : Phase) :
    ContinuousOn (fun τ => pdeOp I (fun _ => 0) (Pfree I.σ τ G) z) (Ici 0) := by
  have hGc : ContDiff ℝ (⊤ : ℕ∞) G := hG.1
  have hGS : PhaseSmooth G := phaseSmooth_of_test hG
  have hσ : 0 < I.σ := I.σ_pos
  have hPc : ∀ g : Phase → ℝ, Continuous g → (∃ C : ℝ, ∀ w, |g w| ≤ C) →
      ContinuousOn (fun τ => Pfree I.σ τ g z) (Ici 0) := fun g hg hC' => by
    obtain ⟨C, hC⟩ := hC'
    exact (Pfree_time_continuous hσ hg hC z).1
  have hlap : ContinuousOn (fun τ => dd_lapSum I G τ z) (Ici 0) := by
    unfold dd_lapSum
    refine dd_contOn_sum _ _ _ fun i _ => ?_
    have hA := hPc _ (dd_D2_cont hGc (ContinuousLinearMap.inl ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
      (ContinuousLinearMap.inl ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)))
      (dd_D2_bound hGS _ _)
    have hC := hPc _ (dd_D2_cont hGc (ContinuousLinearMap.inl ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
      (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)))
      (dd_D2_bound hGS _ _)
    have hC' := hPc _ (dd_D2_cont hGc (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
      (ContinuousLinearMap.inl ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)))
      (dd_D2_bound hGS _ _)
    have hD := hPc _ (dd_D2_cont hGc (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i))
      (ContinuousLinearMap.inr ℝ Pos Pos (stdOrthonormalBasis ℝ Pos i)))
      (dd_D2_bound hGS _ _)
    exact (((continuousOn_id.pow 2).mul hA).add (continuousOn_id.mul (hC.add hC'))).add hD
  have hE : ContinuousOn (fun τ => Pfree I.σ τ (fun w => fderiv ℝ G w
      (ContinuousLinearMap.inl ℝ Pos Pos z.2)) z + I.σ * dd_lapSum I G τ z) (Ici 0) :=
    (hPc _ (dd_grad_cont hGc z.2) (dd_grad_bound hGS z.2)).add (continuousOn_const.mul hlap)
  refine hE.congr fun τ hτ => ?_
  rcases (Set.mem_Ici.1 hτ).eq_or_lt with h0 | hpos
  · subst h0; exact dd_kap_zero I hGc z
  · exact dd_kap_formula I hGc hGS hpos z


/-- The generator `κ` of the reversed flow `ψ_s = P_{t-s} G` at time `s`. -/
noncomputable def dd_kapT (I : Interaction) (G : Phase → ℝ) (t s : ℝ) (z : Phase) : ℝ :=
  pdeOp I (fun _ => 0) (Pfree I.σ (t - s) G) z

/-- Clamped version of `dd_kapT` (so that it is jointly measurable on all of `ℝ × Phase`). -/
noncomputable def dd_kapC (I : Interaction) (G : Phase → ℝ) (t s : ℝ) (z : Phase) : ℝ :=
  dd_kapT I G t (max 0 (min s t)) z

theorem dd_clamp_mem {t : ℝ} (ht0 : 0 ≤ t) (s : ℝ) : max 0 (min s t) ∈ Icc (0 : ℝ) t :=
  ⟨le_max_left _ _, max_le ht0 (min_le_right _ _)⟩

theorem dd_tau_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : ℝ) :
    t - max 0 (min s t) ∈ Icc (0 : ℝ) 1 := by
  have hc := dd_clamp_mem ht0 s
  exact ⟨by linarith [hc.2], by linarith [hc.1]⟩

theorem dd_kapT_cont_on (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G) (t : ℝ)
    (z : Phase) : ContinuousOn (fun s => dd_kapT I G t s z) (Icc 0 t) :=
  (dd_kap_continuousOn I hG z).comp (continuous_const.sub continuous_id).continuousOn
    (fun s hs => sub_nonneg.2 hs.2)

theorem dd_kapC_cont (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G) {t : ℝ}
    (ht0 : 0 ≤ t) (z : Phase) : Continuous (fun s => dd_kapC I G t s z) :=
  (dd_kapT_cont_on I hG t z).comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    (fun s => dd_clamp_mem ht0 s)

theorem dd_kapC_meas_z (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : ℝ) : Measurable (fun z => dd_kapC I G t s z) :=
  dd_pdeOp_meas I (E := fun _ => (0 : Pos)) measurable_const
    (Pfree_contDiff hG I.σ_pos (dd_tau_mem ht0 ht1 s))

theorem dd_kapC_joint (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Measurable (fun p : ℝ × Phase => dd_kapC I G t p.1 p.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := fun s z => dd_kapC I G t s z)
    (fun z => dd_kapC_cont I hG ht0 z) (fun s => dd_kapC_meas_z I hG ht0 ht1 s)

theorem dd_kapC_eq {t s : ℝ} (I : Interaction) (G : Phase → ℝ) (hs : s ∈ Icc (0 : ℝ) t) (z : Phase) :
    dd_kapC I G t s z = dd_kapT I G t s z := by
  unfold dd_kapC
  rw [min_eq_left hs.2, max_eq_right hs.1]

theorem dd_Pfree_bdd (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : ∃ C : ℝ, ∀ z, |Pfree I.σ τ G z| ≤ C := by
  obtain ⟨C, c, hc, hb⟩ := pfree_gauss_bound I hG
  refine ⟨|C|, fun z => ?_⟩
  have h1 := hb τ hτ z
  have hn1 := norm_nonneg (gradient (fun x => Pfree I.σ τ G (x, z.2)) z.1)
  have hn2 := norm_nonneg (gradient (fun v => Pfree I.σ τ G (z.1, v)) z.2)
  have hn3 := abs_nonneg (Laplacian.laplacian (fun v => Pfree I.σ τ G (z.1, v)) z.2)
  have h2 : |Pfree I.σ τ G z| ≤ C * Real.exp (-c * ‖z.2‖ ^ 2) := by linarith
  have he : Real.exp (-c * ‖z.2‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hc.le (sq_nonneg ‖z.2‖)]
  calc |Pfree I.σ τ G z| ≤ C * Real.exp (-c * ‖z.2‖ ^ 2) := h2
    _ ≤ |C| * 1 := mul_le_mul (le_abs_self C) he (Real.exp_nonneg _) (abs_nonneg C)
    _ = |C| := mul_one _

theorem dd_integrable_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {φ : α → ℝ} (hm : Measurable φ) {C : ℝ} (hC : ∀ z, |φ z| ≤ C) : Integrable φ μ :=
  (integrable_const C).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hC z)

/-- Time derivative of `s ↦ P_{t-s} G (z)` for `s < t`. -/
theorem dd_psi_hasDeriv (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G) {t s : ℝ}
    (hs : s < t) (z : Phase) :
    HasDerivAt (fun s => Pfree I.σ (t - s) G z) (-dd_kapT I G t s z) s := by
  have hτ : 0 < t - s := sub_pos.2 hs
  have h1 := pfree_hasDerivAt_time I (phaseSmooth_of_test hG) hτ z
  have h2 : HasDerivAt (fun s : ℝ => t - s) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub t
  have h3 := h1.comp s h2
  have e : -dd_kapT I G t s z = pdeOp I (fun _ => 0) (Pfree I.σ (t - s) G) z * (-1) := by
    unfold dd_kapT; ring
  rw [e]
  exact h3

/-- Fundamental theorem of calculus for `s ↦ P_{t-s} G (z)`. -/
theorem dd_psi_diff (I : Interaction) {G : Phase → ℝ} (hG : IsPhaseTest I.geom G) {t a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbt : b ≤ t) (z : Phase) :
    Pfree I.σ (t - b) G z - Pfree I.σ (t - a) G z = -∫ s in a..b, dd_kapT I G t s z := by
  obtain ⟨C0, hC0⟩ := phaseSmooth_bound (phaseSmooth_of_test hG)
  have hcont := Pfree_time_continuous I.σ_pos hG.1.continuous
    (C0 := C0) (fun w => by rw [← Real.norm_eq_abs]; exact hC0 w) z
  have hfc : ContinuousOn (fun s => Pfree I.σ (t - s) G z) (Icc a b) :=
    hcont.1.comp (continuous_const.sub continuous_id).continuousOn
      (fun s hs => sub_nonneg.2 (hs.2.trans hbt))
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt (fun s => Pfree I.σ (t - s) G z)
      (-dd_kapT I G t x z) x := fun x hx => dd_psi_hasDeriv I hG (hx.2.trans_le hbt) z
  have hint : IntervalIntegrable (fun s => -dd_kapT I G t s z) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact ((dd_kapT_cont_on I hG t z).mono (Icc_subset_Icc ha hbt)).neg
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hfc hderiv hint
  rw [intervalIntegral.integral_neg] at key
  linarith


/-- **Dual Duhamel formula** (blueprint M1). Statement fixed by `harness/blueprint/lean/Limit.lean`. -/
theorem dual_duhamel (I : Interaction) {T : ℝ} (hT : T ∈ Ioc (0 : ℝ) 1) {fIn : Phase → ℝ}
    {f : ℝ → Measure Phase} {E : ℝ → Pos → Pos} (hf : IsLinSol I (T.toNNReal) fIn f E)
    {G : Phase → ℝ} (hG : Measurable G) {C0 : ℝ} (hC0 : ∀ z : Phase, |G z| ≤ C0)
    (hper : ∀ y ∈ I.geom.periods, ∀ z : Phase, G (z.1 + y, z.2) = G z) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) T) :
    ∫ z, G z ∂(f t) = ∫ z, Pfree I.σ t G z ∂(initialMeasure fIn)
      + ∫ s in (0 : ℝ)..t, ∫ z, inner ℝ (E s z.1)
          (gradient (fun v => Pfree I.σ (t - s) G (z.1, v)) z.2) ∂(f s) := by
  sorry

end VPFPChaos
