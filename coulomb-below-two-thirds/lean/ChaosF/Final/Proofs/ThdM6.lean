module

public import ChaosF.Final.Proofs.ThdM5
public import ChaosF.Final.Proofs.ThdM1

/-! # Thermal Hessian bound, step M6: the second-difference bound `thd_hessian`.

Copy of the argument of `flx_hessian` (FluxHes.lean) for thermal data: `l = log f` is `C^2` on the window
(`thd_flh_contDiffAt`), the reference flow exists (`thd_fl_referenceFlow_thermal`), and the Lipschitz bound
`thd_g0_lip` for `g_z(0)` gives the derivative bound for `s ↦ l(0,(x+sy,v)) + l(0,(x-sy,v))`. -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set

/-- **Second-difference bound for `log f` in the position variable**, uniformly over thermal data. -/
theorem thd_hessian (γ T pad C₀ c₀ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f →
    ∀ (z : Phase) (y : Pos),
      |Real.log (f 0 (z.1 + y, z.2)) + Real.log (f 0 (z.1 - y, z.2)) - 2 * Real.log (f 0 z)| ≤ C * ‖y‖ ^ 2 := by
  refine ⟨2 * |thdKG γ T C₀ c₀| + 1, by positivity, fun f hf z y => ?_⟩
  obtain ⟨φ, hφ⟩ := thd_fl_referenceFlow_thermal hf
  have hT := hf.T_pos
  have h0 : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  -- the two lines `s ↦ (0, (z.1 ± s y, z.2))` and their derivatives
  have hcp : ∀ s : ℝ, HasDerivAt (fun u : ℝ => ((0:ℝ), (z.1 + u • y, z.2))) ((0:ℝ), (y, (0:Pos))) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => z.1 + u • y) y s := by
      simpa using ((hasDerivAt_id' s).smul_const y).const_add z.1
    exact (hasDerivAt_const s (0:ℝ)).prodMk (h1.prodMk (hasDerivAt_const s z.2))
  have hcm : ∀ s : ℝ, HasDerivAt (fun u : ℝ => ((0:ℝ), (z.1 - u • y, z.2))) ((0:ℝ), (-y, (0:Pos))) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => z.1 - u • y) (-y) s := by
      simpa using ((hasDerivAt_id' s).smul_const y).const_sub z.1
    exact (hasDerivAt_const s (0:ℝ)).prodMk (h1.prodMk (hasDerivAt_const s z.2))
  have hΨp : ∀ s : ℝ, HasDerivAt (fun u : ℝ => ChaosF.Proofs.flhL f (0, (z.1 + u • y, z.2)))
      (fderiv ℝ (ChaosF.Proofs.flhL f) (0, (z.1 + s • y, z.2)) (0, (y, (0:Pos)))) s := by
    intro s
    have hdiff : DifferentiableAt ℝ (ChaosF.Proofs.flhL f) (0, (z.1 + s • y, z.2)) :=
      (thd_flh_contDiffAt hf (ChaosF.Proofs.flhW_mk h0 (z.1 + s • y, z.2))).differentiableAt (by norm_num)
    exact hdiff.hasFDerivAt.comp_hasDerivAt s (hcp s)
  have hΨm : ∀ s : ℝ, HasDerivAt (fun u : ℝ => ChaosF.Proofs.flhL f (0, (z.1 - u • y, z.2)))
      (fderiv ℝ (ChaosF.Proofs.flhL f) (0, (z.1 - s • y, z.2)) (0, (-y, (0:Pos)))) s := by
    intro s
    have hdiff : DifferentiableAt ℝ (ChaosF.Proofs.flhL f) (0, (z.1 - s • y, z.2)) :=
      (thd_flh_contDiffAt hf (ChaosF.Proofs.flhW_mk h0 (z.1 - s • y, z.2))).differentiableAt (by norm_num)
    exact hdiff.hasFDerivAt.comp_hasDerivAt s (hcm s)
  have hneg : ∀ p : ℝ × Phase, fderiv ℝ (ChaosF.Proofs.flhL f) p (0, (-y, (0:Pos)))
      = -fderiv ℝ (ChaosF.Proofs.flhL f) p (0, (y, (0:Pos))) := by
    intro p
    rw [← map_neg]
    congr 1
    simp
  have hΨ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt
      (fun u : ℝ => ChaosF.Proofs.flhL f (0, (z.1 + u • y, z.2)) + ChaosF.Proofs.flhL f (0, (z.1 - u • y, z.2)))
      (fderiv ℝ (ChaosF.Proofs.flhL f) (0, (z.1 + s • y, z.2)) (0, (y, (0:Pos)))
        - fderiv ℝ (ChaosF.Proofs.flhL f) (0, (z.1 - s • y, z.2)) (0, (y, (0:Pos)))) s := by
    intro s _
    have := (hΨp s).add (hΨm s)
    rw [hneg] at this
    convert this using 1
  have hbd : ∀ s ∈ Icc (0:ℝ) 1,
      ‖fderiv ℝ (ChaosF.Proofs.flhL f) (0, (z.1 + s • y, z.2)) (0, (y, (0:Pos)))
        - fderiv ℝ (ChaosF.Proofs.flhL f) (0, (z.1 - s • y, z.2)) (0, (y, (0:Pos)))‖
        ≤ 2 * |thdKG γ T C₀ c₀| * ‖y‖ ^ 2 := by
    intro s hs
    have hg := thd_g0_lip hf hφ (z.1 + s • y, z.2) (z.1 - s • y, z.2) y
    have hv : (z.1 + s • y, z.2) - (z.1 - s • y, z.2) = ((2 * s) • y, (0:Pos)) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub]
        module
      · simp
    have hΔ : ‖(z.1 + s • y, z.2) - (z.1 - s • y, z.2)‖ ≤ 2 * s * ‖y‖ := by
      rw [hv, Prod.norm_def]
      apply max_le
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
      · simp only [norm_zero]
        exact mul_nonneg (by linarith [hs.1]) (norm_nonneg _)
    rw [Real.norm_eq_abs]
    have hy := norm_nonneg y
    calc ‖fderiv ℝ (ChaosF.Proofs.flhL f) (0, (z.1 + s • y, z.2)) (0, (y, (0:Pos)))
          - fderiv ℝ (ChaosF.Proofs.flhL f) (0, (z.1 - s • y, z.2)) (0, (y, (0:Pos)))‖
        ≤ thdKG γ T C₀ c₀ * (‖y‖ * ‖(z.1 + s • y, z.2) - (z.1 - s • y, z.2)‖) := hg
      _ ≤ |thdKG γ T C₀ c₀| * (‖y‖ * (2 * s * ‖y‖)) :=
          mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left hΔ hy) (by positivity) (abs_nonneg _)
      _ ≤ |thdKG γ T C₀ c₀| * (‖y‖ * (2 * 1 * ‖y‖)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul_of_nonneg_left _ hy
          nlinarith [hs.2, hs.1]
      _ = 2 * |thdKG γ T C₀ c₀| * ‖y‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => ChaosF.Proofs.flhL f (0, (z.1 + u • y, z.2)) + ChaosF.Proofs.flhL f (0, (z.1 - u • y, z.2)))
    (f' := fun s => fderiv ℝ (ChaosF.Proofs.flhL f) (0, (z.1 + s • y, z.2)) (0, (y, (0:Pos)))
        - fderiv ℝ (ChaosF.Proofs.flhL f) (0, (z.1 - s • y, z.2)) (0, (y, (0:Pos))))
    (fun s hs => (hΨ s hs).hasDerivWithinAt) hbd (convex_Icc 0 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hE : (ChaosF.Proofs.flhL f (0, (z.1 + (1:ℝ) • y, z.2)) + ChaosF.Proofs.flhL f (0, (z.1 - (1:ℝ) • y, z.2)))
      - (ChaosF.Proofs.flhL f (0, (z.1 + (0:ℝ) • y, z.2)) + ChaosF.Proofs.flhL f (0, (z.1 - (0:ℝ) • y, z.2)))
      = Real.log (f 0 (z.1 + y, z.2)) + Real.log (f 0 (z.1 - y, z.2)) - 2 * Real.log (f 0 z) := by
    simp only [ChaosF.Proofs.flhL, one_smul, zero_smul, add_zero, sub_zero, Prod.mk.eta]
    ring
  have hfin : ‖(ChaosF.Proofs.flhL f (0, (z.1 + (1:ℝ) • y, z.2)) + ChaosF.Proofs.flhL f (0, (z.1 - (1:ℝ) • y, z.2)))
      - (ChaosF.Proofs.flhL f (0, (z.1 + (0:ℝ) • y, z.2)) + ChaosF.Proofs.flhL f (0, (z.1 - (0:ℝ) • y, z.2)))‖
      ≤ 2 * |thdKG γ T C₀ c₀| * ‖y‖ ^ 2 * ‖(1:ℝ) - 0‖ := hmvt
  rw [hE] at hfin
  simp only [Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hfin
  have hy2 : 0 ≤ ‖y‖ ^ 2 := by positivity
  have hsum : (2 * |thdKG γ T C₀ c₀| + 1) * ‖y‖ ^ 2 = 2 * |thdKG γ T C₀ c₀| * ‖y‖ ^ 2 + ‖y‖ ^ 2 := by ring
  linarith [hfin, hy2, hsum]

end ChaosF.Thd
