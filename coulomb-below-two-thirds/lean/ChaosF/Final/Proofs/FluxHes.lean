module

public import ChaosF.Setting.Basic
public import ChaosF.Final.Proofs.FluxHesB

/-! # Part F, flux correction (F5, step A): the second-difference bound for `log f_0`.

`flx_HessStmt T pad C₀ c₀` says: there is `C > 0`, depending on `T pad C₀ c₀` only, such that for every datum `f` of the
class `ChaosData T pad C₀ c₀` and all `z = (x, v)`, `y`:
`|log f_0(x+y, v) + log f_0(x-y, v) - 2 log f_0(x, v)| <= C |y|^2`.

This is the bound `||D_x^2 log f_0||_infty < infty` of the paper (L11530-11540).

Proof (`flx_hessian`, helpers in `FluxHesA.lean`, `FluxHesB.lean`): `l = log f` is `C^2` on the window and satisfies the
transport equation `D l (1, (v, E)) = 0`; differentiating it along `(0, w)` and using the symmetry of `D^2 l` gives
`a_z' = -g_z`, `g_z' = <score, DE e>` along the reference flow `s ↦ (s, Φ_s z)` (`Φ` from `RepulsiveChaos.referenceFlow_exists`),
where `a_z(s) = D l(s, Φ_s z)(0,(0,e)) = -<score, e>` and `g_z(s) = D l(s, Φ_s z)(0,(e,0))`. The mean value inequality for
`(T-s) g_z(s) - a_z(s)` gives `|g_z(0) - g_{z'}(0)| <= K |e| |z - z'|` (the flow is Lipschitz by Grönwall). Integrating
`s ↦ g_{(x+sy,v)}(0) - g_{(x-sy,v)}(0)` over `[0,1]` gives the second difference bound. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- The second-difference bound for `log f_0` in the position variable, uniformly over the class `ChaosData`. -/
def flx_HessStmt (T pad C₀ c₀ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ (z : Phase) (y : Pos),
      |Real.log (f 0 (z.1 + y, z.2)) + Real.log (f 0 (z.1 - y, z.2)) - 2 * Real.log (f 0 z)| ≤ C * ‖y‖ ^ 2

/-- General form of `flx_HessStmt` for a class `Cls` of densities: the Hessian bound is an input of the general flux
theorem (`flx_F5_ofG`), proved here only for `ChaosData`. -/
def flx_HessG (T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (z : Phase) (y : Pos),
      |Real.log (f 0 (z.1 + y, z.2)) + Real.log (f 0 (z.1 - y, z.2)) - 2 * Real.log (f 0 z)| ≤ C * ‖y‖ ^ 2

theorem flx_HessStmt_iff (T pad C₀ c₀ : ℝ) :
    flx_HessStmt T pad C₀ c₀ ↔ flx_HessG T (ChaosData T pad C₀ c₀) := Iff.rfl

/-- The auxiliary function `H(u) = (T-u) g_z(u) - a_z(u) - ((T-u) g_{z'}(u) - a_{z'}(u))`. -/
noncomputable def flhH (T : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (z z' : Phase) (e : Pos)
    (u : ℝ) : ℝ :=
  ((T - u) * fderiv ℝ (flhL f) (u, φ u 0 z) (0, (e, 0)) - fderiv ℝ (flhL f) (u, φ u 0 z) (0, (0, e)))
    - ((T - u) * fderiv ℝ (flhL f) (u, φ u 0 z') (0, (e, 0)) - fderiv ℝ (flhL f) (u, φ u 0 z') (0, (0, e)))

theorem flh_g0_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) (z z' : Phase) (e : Pos) :
    |fderiv ℝ (flhL f) (0, z) (0, (e, 0)) - fderiv ℝ (flhL f) (0, z') (0, (e, 0))|
      ≤ flhK T C * ‖e‖ * ‖z - z'‖ := by
  have hT := hf.T_pos
  have h0 : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  have hC0 := hf.C_pos.le
  have hΛ0 : 0 ≤ Real.exp ((1 + C) * T) := (Real.exp_pos _).le
  -- the mean value inequality for `H` on `[0, T]`
  have hH : ∀ s ∈ Icc (0:ℝ) T, HasDerivWithinAt (flhH T f φ z z' e)
      ((T - s) * inner ℝ (score f s (φ s 0 z)) (fderiv ℝ (E f s) (φ s 0 z).1 e)
        - (T - s) * inner ℝ (score f s (φ s 0 z')) (fderiv ℝ (E f s) (φ s 0 z').1 e)) (Icc 0 T) s := by
    intro s hs
    have hsw : s ∈ paddedWindow T pad := ⟨by linarith [hs.1, hf.pad_pos], by linarith [hs.2, hf.pad_pos]⟩
    exact ((flh_H_hasDeriv hf hφ hsw z e).sub (flh_H_hasDeriv hf hφ hsw z' e)).hasDerivWithinAt
  have hbound : ∀ s ∈ Icc (0:ℝ) T,
      ‖(T - s) * inner ℝ (score f s (φ s 0 z)) (fderiv ℝ (E f s) (φ s 0 z).1 e)
        - (T - s) * inner ℝ (score f s (φ s 0 z')) (fderiv ℝ (E f s) (φ s 0 z').1 e)‖
        ≤ T * (2 * C ^ 2 * Real.exp ((1 + C) * T) * ‖e‖ * ‖z - z'‖) := by
    intro s hs
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hs.2] : (0:ℝ) ≤ T - s)]
    exact mul_le_mul (by linarith [hs.1]) (flh_gdiff hf hφ hs z z' e) (abs_nonneg _) hT.le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hH hbound (convex_Icc 0 T)
    (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
  -- the boundary values
  have hHT : flhH T f φ z z' e T = -(fderiv ℝ (flhL f) (T, φ T 0 z) (0, (0, e))
      - fderiv ℝ (flhL f) (T, φ T 0 z') (0, (0, e))) := by
    unfold flhH; ring
  have hH0 : flhH T f φ z z' e 0 = T * (fderiv ℝ (flhL f) (0, z) (0, (e, 0))
      - fderiv ℝ (flhL f) (0, z') (0, (e, 0)))
      - (fderiv ℝ (flhL f) (0, z) (0, (0, e)) - fderiv ℝ (flhL f) (0, z') (0, (0, e))) := by
    unfold flhH
    rw [hφ.self 0 h0 z, hφ.self 0 h0 z']
    ring
  have hAT := flh_A_diff hf hφ (s := T) ⟨hT.le, le_rfl⟩ z z' e
  have hA0 := flh_A_diff hf hφ (s := 0) ⟨le_rfl, hT.le⟩ z z' e
  rw [hφ.self 0 h0 z, hφ.self 0 h0 z'] at hA0
  have hHT' : |flhH T f φ z z' e T| ≤ C * Real.exp ((1 + C) * T) * ‖z - z'‖ * ‖e‖ := by
    rw [hHT, abs_neg]; exact hAT
  have hm : |flhH T f φ z z' e T - flhH T f φ z z' e 0|
      ≤ T * (2 * C ^ 2 * Real.exp ((1 + C) * T) * ‖e‖ * ‖z - z'‖) * T := by
    have := hmvt
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos hT] at this
    exact this
  have hsplit : |flhH T f φ z z' e 0| ≤ |flhH T f φ z z' e T - flhH T f φ z z' e 0|
      + |flhH T f φ z z' e T| := by
    have := abs_sub_le (flhH T f φ z z' e 0) (flhH T f φ z z' e T) 0
    rw [sub_zero, sub_zero, abs_sub_comm (flhH T f φ z z' e 0)] at this
    exact this
  -- `T * D = H(0) + A(0)` with `|T D| ≤ 2 Q + T^2 K₁ ‖e‖ ‖z-z'‖`
  set D := fderiv ℝ (flhL f) (0, z) (0, (e, 0)) - fderiv ℝ (flhL f) (0, z') (0, (e, 0)) with hD
  set A0 := fderiv ℝ (flhL f) (0, z) (0, (0, e)) - fderiv ℝ (flhL f) (0, z') (0, (0, e)) with hA0def
  have hTD : |T * D| ≤ 2 * (C * Real.exp ((1 + C) * T) * ‖z - z'‖ * ‖e‖)
      + T * (2 * C ^ 2 * Real.exp ((1 + C) * T) * ‖e‖ * ‖z - z'‖) * T := by
    have e1 : T * D = flhH T f φ z z' e 0 + A0 := by rw [hH0]; ring
    have hA0' : |A0| ≤ C * Real.exp ((1 + C) * T) * ‖z - z'‖ * ‖e‖ := hA0
    have := abs_add_le (flhH T f φ z z' e 0) A0
    rw [← e1] at this
    linarith [abs_nonneg D]
  have hTD' : |D| * T ≤ flhK T C * ‖e‖ * ‖z - z'‖ * T := by
    have habs : |T * D| = T * |D| := by rw [abs_mul, abs_of_pos hT]
    have hfk : flhK T C * ‖e‖ * ‖z - z'‖ * T
        = 2 * (C * Real.exp ((1 + C) * T) * ‖z - z'‖ * ‖e‖)
          + T * (2 * C ^ 2 * Real.exp ((1 + C) * T) * ‖e‖ * ‖z - z'‖) * T := by
      unfold flhK; field_simp
    calc |D| * T = T * |D| := mul_comm _ _
      _ = |T * D| := habs.symm
      _ ≤ _ := hTD
      _ = _ := hfk.symm
  exact le_of_mul_le_mul_right hTD' hT

theorem flx_hessian (T pad C₀ c₀ : ℝ) : flx_HessStmt T pad C₀ c₀ := by
  refine ⟨2 * |flhK T C₀| + 1, by positivity, fun f hf z y => ?_⟩
  obtain ⟨φ, hφ, -⟩ := RepulsiveChaos.referenceFlow_exists hf.toRepulsive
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
  have hΨp : ∀ s : ℝ, HasDerivAt (fun u : ℝ => flhL f (0, (z.1 + u • y, z.2)))
      (fderiv ℝ (flhL f) (0, (z.1 + s • y, z.2)) (0, (y, (0:Pos)))) s := by
    intro s
    have hdiff : DifferentiableAt ℝ (flhL f) (0, (z.1 + s • y, z.2)) :=
      (flh_contDiffAt hf (flhW_mk h0 (z.1 + s • y, z.2))).differentiableAt (by norm_num)
    exact hdiff.hasFDerivAt.comp_hasDerivAt s (hcp s)
  have hΨm : ∀ s : ℝ, HasDerivAt (fun u : ℝ => flhL f (0, (z.1 - u • y, z.2)))
      (fderiv ℝ (flhL f) (0, (z.1 - s • y, z.2)) (0, (-y, (0:Pos)))) s := by
    intro s
    have hdiff : DifferentiableAt ℝ (flhL f) (0, (z.1 - s • y, z.2)) :=
      (flh_contDiffAt hf (flhW_mk h0 (z.1 - s • y, z.2))).differentiableAt (by norm_num)
    exact hdiff.hasFDerivAt.comp_hasDerivAt s (hcm s)
  have hneg : ∀ p : ℝ × Phase, fderiv ℝ (flhL f) p (0, (-y, (0:Pos)))
      = -fderiv ℝ (flhL f) p (0, (y, (0:Pos))) := by
    intro p
    rw [← map_neg]
    congr 1
    simp
  have hΨ : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt
      (fun u : ℝ => flhL f (0, (z.1 + u • y, z.2)) + flhL f (0, (z.1 - u • y, z.2)))
      (fderiv ℝ (flhL f) (0, (z.1 + s • y, z.2)) (0, (y, (0:Pos)))
        - fderiv ℝ (flhL f) (0, (z.1 - s • y, z.2)) (0, (y, (0:Pos)))) s := by
    intro s _
    have := (hΨp s).add (hΨm s)
    rw [hneg] at this
    convert this using 1
  have hbd : ∀ s ∈ Icc (0:ℝ) 1,
      ‖fderiv ℝ (flhL f) (0, (z.1 + s • y, z.2)) (0, (y, (0:Pos)))
        - fderiv ℝ (flhL f) (0, (z.1 - s • y, z.2)) (0, (y, (0:Pos)))‖ ≤ 2 * |flhK T C₀| * ‖y‖ ^ 2 := by
    intro s hs
    have hg := flh_g0_lip hf hφ (z.1 + s • y, z.2) (z.1 - s • y, z.2) y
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
    calc |fderiv ℝ (flhL f) (0, (z.1 + s • y, z.2)) (0, (y, (0:Pos)))
          - fderiv ℝ (flhL f) (0, (z.1 - s • y, z.2)) (0, (y, (0:Pos)))|
        ≤ flhK T C₀ * ‖y‖ * ‖(z.1 + s • y, z.2) - (z.1 - s • y, z.2)‖ := hg
      _ ≤ |flhK T C₀| * ‖y‖ * (2 * s * ‖y‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) hy) hΔ (norm_nonneg _)
            (mul_nonneg (abs_nonneg _) hy)
      _ ≤ |flhK T C₀| * ‖y‖ * (2 * 1 * ‖y‖) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) hy)
          nlinarith [hs.2, hs.1]
      _ = 2 * |flhK T C₀| * ‖y‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => flhL f (0, (z.1 + u • y, z.2)) + flhL f (0, (z.1 - u • y, z.2)))
    (f' := fun s => fderiv ℝ (flhL f) (0, (z.1 + s • y, z.2)) (0, (y, (0:Pos)))
        - fderiv ℝ (flhL f) (0, (z.1 - s • y, z.2)) (0, (y, (0:Pos))))
    (fun s hs => (hΨ s hs).hasDerivWithinAt) hbd (convex_Icc 0 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hE : (flhL f (0, (z.1 + (1:ℝ) • y, z.2)) + flhL f (0, (z.1 - (1:ℝ) • y, z.2)))
      - (flhL f (0, (z.1 + (0:ℝ) • y, z.2)) + flhL f (0, (z.1 - (0:ℝ) • y, z.2)))
      = Real.log (f 0 (z.1 + y, z.2)) + Real.log (f 0 (z.1 - y, z.2)) - 2 * Real.log (f 0 z) := by
    simp only [flhL, one_smul, zero_smul, add_zero, sub_zero, Prod.mk.eta]
    ring
  have hfin : ‖(flhL f (0, (z.1 + (1:ℝ) • y, z.2)) + flhL f (0, (z.1 - (1:ℝ) • y, z.2)))
      - (flhL f (0, (z.1 + (0:ℝ) • y, z.2)) + flhL f (0, (z.1 - (0:ℝ) • y, z.2)))‖
      ≤ 2 * |flhK T C₀| * ‖y‖ ^ 2 * ‖(1:ℝ) - 0‖ := hmvt
  rw [hE] at hfin
  simp only [Real.norm_eq_abs, sub_zero, norm_one, mul_one] at hfin
  have hy2 : 0 ≤ ‖y‖ ^ 2 := by positivity
  have hsum : (2 * |flhK T C₀| + 1) * ‖y‖ ^ 2 = 2 * |flhK T C₀| * ‖y‖ ^ 2 + ‖y‖ ^ 2 := by ring
  linarith [hfin, hy2, hsum]

end ChaosF.Proofs
