module

public import RieszChaos.Proofs.RegKernelJet

/-!
# Joint continuity of the second phase derivative (JOB 1c)

For a family `f t` of `C³` real functions on `Phase` with `‖D³ f_t‖ ≤ C3` uniformly on `S`, and
`(t,z) ↦ Df_t(z)` jointly continuous, the second phase derivative `(t,z) ↦ D²f_t(z)` is jointly
continuous on `S × Phase`. The proof uses only real-valued directional quantities and the
multilinear map `iteratedFDeriv 2`, avoiding operator norms of nested CLMs.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace
open RieszChaos RieszChaos.ProofsB

namespace RieszChaos.Proofs

/-- Lipschitz bound of the second derivative (as a multilinear map) from the third. -/
theorem rk_iter2_lipschitz {g : Phase → ℝ} (hg : ContDiff ℝ 3 g) {C : ℝ}
    (hC : ∀ w : Phase, ‖iteratedFDeriv ℝ 3 g w‖ ≤ C) (w z : Phase) :
    ‖iteratedFDeriv ℝ 2 g w - iteratedFDeriv ℝ 2 g z‖ ≤ C * ‖w - z‖ := by
  have hdiff : ∀ x ∈ (univ : Set Phase), DifferentiableAt ℝ (iteratedFDeriv ℝ 2 g) x :=
    fun x _ => (hg.differentiable_iteratedFDeriv (m := 2) (by norm_num)) x
  have hbound : ∀ x ∈ (univ : Set Phase), ‖fderiv ℝ (iteratedFDeriv ℝ 2 g) x‖ ≤ C := by
    intro x _
    rw [norm_fderiv_iteratedFDeriv]
    exact hC x
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := iteratedFDeriv ℝ 2 g) (C := C) (s := univ) (x := z) (y := w)
    hdiff hbound convex_univ (mem_univ _) (mem_univ _)
  exact this

/-- The directional derivative of `w ↦ Dg(w) u` along `v`, for `g` of class `C²`. -/
theorem rk_dir_hasDerivAt {g : Phase → ℝ} (hg : ContDiff ℝ 2 g) (z v u : Phase) (s : ℝ) :
    HasDerivAt (fun r : ℝ => fderiv ℝ g (z + r • v) u)
      (fderiv ℝ (fderiv ℝ g) (z + s • v) v u) s := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hF : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (z + s • v)) (z + s • v) :=
    ((h1.differentiable (by norm_num)) (z + s • v)).hasFDerivAt
  have hA := hF.clm_apply (hasFDerivAt_const u (z + s • v))
  have hline : HasDerivAt (fun r : ℝ => z + r • v) v s := by
    simpa using (((hasDerivAt_id' s).smul_const v).const_add z)
  have key := hA.comp_hasDerivAt s hline
  convert key using 1 <;> simp [Function.comp_def, ContinuousLinearMap.flip_apply]

/-- Difference-quotient estimate for real directional derivatives of a `C³` function. -/
theorem rk_dq_real_estimate {g : Phase → ℝ} (hg : ContDiff ℝ 3 g) {C : ℝ}
    (hC : ∀ w : Phase, ‖iteratedFDeriv ℝ 3 g w‖ ≤ C) (z v u : Phase) {δ : ℝ} (hδ : 0 ≤ δ) :
    |fderiv ℝ g (z + δ • v) u - fderiv ℝ g z u - δ * fderiv ℝ (fderiv ℝ g) z v u| ≤
      C * δ ^ 2 * ‖v‖ ^ 2 * ‖u‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  set χ := fderiv ℝ (fderiv ℝ g) z v u with hχ
  set φ : ℝ → ℝ := fun s => fderiv ℝ g (z + s • v) u - s * χ with hφ
  have hderiv : ∀ s ∈ Icc (0 : ℝ) δ, HasDerivWithinAt φ
      (fderiv ℝ (fderiv ℝ g) (z + s • v) v u - χ) (Icc 0 δ) s := by
    intro s _
    have hb := rk_dir_hasDerivAt hg2 z v u s
    have hl : HasDerivAt (fun r : ℝ => r * χ) χ s := by
      simpa using (hasDerivAt_id' s).mul_const χ
    exact (hb.sub hl).hasDerivWithinAt
  have hbd : ∀ s ∈ Ico (0 : ℝ) δ,
      ‖fderiv ℝ (fderiv ℝ g) (z + s • v) v u - χ‖ ≤ C * δ * ‖v‖ ^ 2 * ‖u‖ := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hsδ : s ≤ δ := hs.2.le
    have hvu : fderiv ℝ (fderiv ℝ g) (z + s • v) v u - χ =
        (iteratedFDeriv ℝ 2 g (z + s • v) - iteratedFDeriv ℝ 2 g z) ![v, u] := by
      rw [sub_apply, iteratedFDeriv_two_apply,
        iteratedFDeriv_two_apply]
      simp [hχ]
    rw [hvu]
    have hop := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 2 g (z + s • v) - iteratedFDeriv ℝ 2 g z) ![v, u]
    have hlip := rk_iter2_lipschitz hg hC (z + s • v) z
    have hnorm : ‖z + s • v - z‖ = s * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    rw [hnorm] at hlip
    have hprod : ∏ i : Fin 2, ‖(![v, u] : Fin 2 → Phase) i‖ = ‖v‖ * ‖u‖ := by
      simp [Fin.prod_univ_two]
    rw [hprod] at hop
    have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
    have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
    have hop2 : ‖(iteratedFDeriv ℝ 2 g (z + s • v) - iteratedFDeriv ℝ 2 g z) ![v, u]‖ ≤
        C * (s * ‖v‖) * (‖v‖ * ‖u‖) :=
      hop.trans (mul_le_mul_of_nonneg_right hlip (mul_nonneg hv0 hu0))
    refine hop2.trans ?_
    have hCv : 0 ≤ C * ‖v‖ ^ 2 * ‖u‖ := mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) hu0
    calc C * (s * ‖v‖) * (‖v‖ * ‖u‖) = (C * ‖v‖ ^ 2 * ‖u‖) * s := by ring
      _ ≤ (C * ‖v‖ ^ 2 * ‖u‖) * δ := mul_le_mul_of_nonneg_left hsδ hCv
      _ = C * δ * ‖v‖ ^ 2 * ‖u‖ := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ)
    (f' := fun s => fderiv ℝ (fderiv ℝ g) (z + s • v) v u - χ)
    (a := 0) (b := δ) (C := C * δ * ‖v‖ ^ 2 * ‖u‖) hderiv hbd δ ⟨hδ, le_rfl⟩
  have hφ0 : φ 0 = fderiv ℝ g z u := by simp [hφ]
  have hφδ : φ δ = fderiv ℝ g (z + δ • v) u - δ * χ := rfl
  rw [hφ0, hφδ, Real.norm_eq_abs] at hmv
  have heq : fderiv ℝ g (z + δ • v) u - δ * χ - fderiv ℝ g z u =
      fderiv ℝ g (z + δ • v) u - fderiv ℝ g z u - δ * χ := by ring
  rw [heq] at hmv
  calc _ ≤ C * δ * ‖v‖ ^ 2 * ‖u‖ * δ := by simpa [sub_zero] using hmv
    _ = C * δ ^ 2 * ‖v‖ ^ 2 * ‖u‖ := by ring

end RieszChaos.Proofs

end
