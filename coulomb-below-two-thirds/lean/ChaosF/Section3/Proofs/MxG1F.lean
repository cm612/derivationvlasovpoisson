module

public import ChaosF.Section3.Proofs.MxG1D
public import ChaosF.Section3.Proofs.CpComm
public import ChaosF.Section3.Proofs.MxG1FA

/-! # Part F, Section 3: the mixed x/v second derivative of the test function (FILE MxG1F, prefix `mx_`)

Statement `mx_gs_a4`: for `‖y‖ ≤ 2‖v‖`, the x-derivative in direction `y` of the second
velocity derivative of `gs(x,·)` at `v` is bounded on the test directions `k, l`. The exchange of
the derivatives is `mx_exch` (symmetry of third derivatives, from `CpComm`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- Exchange of the x-derivative with the second velocity derivative of a smooth `Φ(x,v)`. -/
lemma mx_exch (Φ : Pos × Pos → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (x v y k l : Pos) :
    fderiv ℝ (fun x' => iteratedFDeriv ℝ 2 (fun v' => Φ (x', v')) v ![k, l]) x y =
      iteratedFDeriv ℝ 2 (fun v' => fderiv ℝ (fun x' => Φ (x', v')) x y) v ![k, l] := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) := hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hR : Differentiable ℝ (fderiv ℝ (fderiv ℝ Φ)) :=
    (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have hDΦ : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  have hT2 : ∀ x' : Pos, iteratedFDeriv ℝ 2 (fun v' => Φ (x', v')) v ![k, l] =
      fderiv ℝ (fderiv ℝ (fun v' => Φ (x', v'))) v k l := by
    intro x'
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hT : ∀ x' : Pos, iteratedFDeriv ℝ 2 (fun v' => Φ (x', v')) v ![k, l] =
      cp_Theta (ContinuousLinearMap.inr ℝ Pos Pos) (fderiv ℝ (fderiv ℝ Φ) (x', v)) k l := by
    intro x'
    rw [hT2, show fderiv ℝ (fderiv ℝ (fun v' => Φ (x', v'))) v =
      fderiv ℝ (fun v'' => fderiv ℝ (fun v' => Φ (x', v')) v'') v from rfl,
      cp_hg_identity hΦ x' v]
  have hd : Differentiable ℝ (fun x' => iteratedFDeriv ℝ 2 (fun v' => Φ (x', v')) v ![k, l]) := by
    have hRx : Differentiable ℝ (fun x' : Pos => fderiv ℝ (fderiv ℝ Φ) (x', v)) :=
      hR.comp (differentiable_id.prodMk (differentiable_const v))
    have hA : Differentiable ℝ (fun x' : Pos =>
        cp_Theta (ContinuousLinearMap.inr ℝ Pos Pos) (fderiv ℝ (fderiv ℝ Φ) (x', v))) := by
      fun_prop
    have e : (fun x' => iteratedFDeriv ℝ 2 (fun v' => Φ (x', v')) v ![k, l]) =
        fun x' => cp_Theta (ContinuousLinearMap.inr ℝ Pos Pos) (fderiv ℝ (fderiv ℝ Φ) (x', v)) k l :=
      funext hT
    rw [e]
    exact (hA.clm_apply (differentiable_const k)).clm_apply (differentiable_const l)
  have hc : HasDerivAt (fun h : ℝ => x + h • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  have hx0 : (fun h : ℝ => x + h • y) 0 = x := by simp
  have h1 := (hd x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc hx0.symm
  have hq := cp_comm hΦ hc v
  have hq2 := (hq.clm_apply (hasDerivAt_const (0 : ℝ) k)).clm_apply (hasDerivAt_const (0 : ℝ) l)
  simp only [map_zero, add_zero] at hq2
  have hfunq : ((fun x' => iteratedFDeriv ℝ 2 (fun v' => Φ (x', v')) v ![k, l]) ∘
      (fun h : ℝ => x + h • y)) =
      fun h => fderiv ℝ (fun v'' => fderiv ℝ (fun v' => Φ ((fun h : ℝ => x + h • y) h, v')) v'') v k l := by
    funext h
    simp only [Function.comp]
    rw [hT2]
  rw [hfunq] at h1
  have key := h1.unique hq2
  have hG : ∀ v' : Pos, fderiv ℝ (fun x' => Φ (x', v')) x y = fderiv ℝ Φ (x, v') (y, 0) := by
    intro v'
    have hc1 := ((hDΦ (x, v')).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x v')).fderiv
    have hfn : (fun x' => Φ (x', v')) = Φ ∘ (fun x' => (x', v')) := rfl
    rw [hfn, hc1]
    simp
  have hfun : (fun v' => fderiv ℝ (fun x' => Φ (x', v')) x y) = fun v' => fderiv ℝ Φ (x, v') (y, 0) :=
    funext hG
  rw [hfun, iteratedFDeriv_two_apply, key]
  simp only [zero_smul, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Second derivative of a product of two smooth scalar functions (Leibniz, operator norm). -/
lemma mx_two_mul_le {f g : Pos → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (v : Pos) :
    ‖iteratedFDeriv ℝ 2 (fun y => f y * g y) v‖ ≤
      ‖f v‖ * ‖iteratedFDeriv ℝ 2 g v‖ + 2 * (‖iteratedFDeriv ℝ 1 f v‖ * ‖iteratedFDeriv ℝ 1 g v‖) +
        ‖iteratedFDeriv ℝ 2 f v‖ * ‖g v‖ := by
  have h := norm_iteratedFDeriv_mul_le hf hg v (n := 2) (by simp)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  rw [show (2:ℕ) - 0 = 2 from rfl, show (2:ℕ) - 1 = 1 from rfl, show (2:ℕ) - 2 = 0 from rfl] at h
  norm_num at h
  simp only [norm_iteratedFDeriv_one, Real.norm_eq_abs] at h ⊢
  linarith

/-- Inner product with a fixed vector of a smooth map: the `j`-th derivative. -/
lemma mx_inner_iter (w : Pos) {E : Pos → Pos} (hE : ContDiff ℝ (⊤ : ℕ∞) E) (v : Pos) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun v' => inner ℝ w (E v')) v‖ ≤ ‖w‖ * ‖iteratedFDeriv ℝ j E v‖ := by
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (innerSL ℝ w)
    (hE.contDiffAt (x := v)) (n := j) (by simp)
  rw [innerSL_apply_norm] at h
  exact h

/-- Second derivative of `s2 · (f1 g1 + f2 g2)` (operator norm). -/
lemma mx_d2_gen {f1 f2 g1 g2 : Pos → ℝ} (hf1 : ContDiff ℝ (⊤ : ℕ∞) f1)
    (hf2 : ContDiff ℝ (⊤ : ℕ∞) f2) (hg1 : ContDiff ℝ (⊤ : ℕ∞) g1)
    (hg2 : ContDiff ℝ (⊤ : ℕ∞) g2) (s2 : ℝ) (hs2 : 0 ≤ s2) (v : Pos) :
    ‖iteratedFDeriv ℝ 2 (fun v' => s2 * (f1 v' * g1 v' + f2 v' * g2 v')) v‖ ≤
      s2 * ((‖f1 v‖ * ‖iteratedFDeriv ℝ 2 g1 v‖ + 2 * (‖iteratedFDeriv ℝ 1 f1 v‖ * ‖iteratedFDeriv ℝ 1 g1 v‖)
        + ‖iteratedFDeriv ℝ 2 f1 v‖ * ‖g1 v‖) +
        (‖f2 v‖ * ‖iteratedFDeriv ℝ 2 g2 v‖ + 2 * (‖iteratedFDeriv ℝ 1 f2 v‖ * ‖iteratedFDeriv ℝ 1 g2 v‖)
        + ‖iteratedFDeriv ℝ 2 f2 v‖ * ‖g2 v‖)) := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun y => f1 y * g1 y) := hf1.mul hg1
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun y => f2 y * g2 y) := hf2.mul hg2
  have hsm : (fun v' => s2 * (f1 v' * g1 v' + f2 v' * g2 v')) =
      s2 • ((fun y => f1 y * g1 y) + (fun y => f2 y * g2 y)) := by
    funext v'
    simp [smul_eq_mul]
  have hsum : ContDiffAt ℝ 2 ((fun y => f1 y * g1 y) + (fun y => f2 y * g2 y)) v :=
    (hφ.add hψ).contDiffAt.of_le (by simp)
  have hφa : ContDiffAt ℝ 2 (fun y => f1 y * g1 y) v := hφ.contDiffAt.of_le (by simp)
  have hψa : ContDiffAt ℝ 2 (fun y => f2 y * g2 y) v := hψ.contDiffAt.of_le (by simp)
  rw [hsm, iteratedFDeriv_const_smul_apply hsum, iteratedFDeriv_add_apply hφa hψa, norm_smul,
    Real.norm_of_nonneg hs2]
  have hA := mx_two_mul_le hf1 hg1 v
  have hB := mx_two_mul_le hf2 hg2 v
  exact mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add hA hB)) hs2

/-- Evaluation of a second derivative on `![k, l]`. -/
lemma mx_d2_apply_le (φ : Pos → ℝ) (v k l : Pos) :
    |iteratedFDeriv ℝ 2 φ v ![k, l]| ≤ ‖iteratedFDeriv ℝ 2 φ v‖ * ‖k‖ * ‖l‖ := by
  have h := (iteratedFDeriv ℝ 2 φ v).le_opNorm ![k, l]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [Real.norm_eq_abs] at h
  linarith

/-- The test-function bound `a4` (the x-derivative of the second velocity derivative). -/
theorem mx_gs_a4 (M : ℕ) : ∃ C : ℝ, ∀ (vs W hh A0 bb ε s2 : ℝ) (x v y k l : Pos),
    0 < W → W ≤ 1 → 0 ≤ vs → 0 ≤ A0 → 0 < bb → 0 < hh → 0 < ε → 0 ≤ s2 → ‖y‖ ≤ 2 * ‖v‖ →
    |fderiv ℝ (fun x' => iteratedFDeriv ℝ 2 (fun v' => mx_gs vs W M hh A0 bb ε s2 x' v') v ![k, l]) x y| ≤
      C * (1 + Real.log (1 + 8 * hh / ε)) * s2 * mx_Gam vs W M v *
        ((‖v‖ ^ 2 * mx_c W v / W ^ 2 / (ε + ‖x‖)) * (if ‖x‖ ≤ mx_pw hh A0 bb W v then 1 else 0) +
          mx_c W v / mx_pw hh A0 bb W v * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0)) *
        ‖k‖ * ‖l‖ := by
  obtain ⟨C1, hC1⟩ := mx_om_bound
  obtain ⟨C2, hC2⟩ := mx_om_dv_dx_bound
  obtain ⟨C3, hC3⟩ := mx_E_bound M
  obtain ⟨C4, hC4⟩ := mx_E_deriv2_bound M
  obtain ⟨C5, hC5⟩ := mx_DG_upper
  refine ⟨8 * |C2| * |C3| + 4 * |C1| * |C5| * (|C4| + 3 * |C3|) + 4 * |C1| * |C4| * |C5|, ?_⟩
  intro vs W hh A0 bb ε s2 x v y k l hW hW1 hvs hA hb hh0 hε hs2 hy
  have hΦ := mx_gs_contDiff vs W M hh A0 bb ε s2 hW hW1 hvs hA hb hh0 hε
  have hEx : fderiv ℝ (fun x' => iteratedFDeriv ℝ 2 (fun v' => mx_gs vs W M hh A0 bb ε s2 x' v') v ![k, l]) x y =
      iteratedFDeriv ℝ 2 (fun v' => fderiv ℝ (fun x' => mx_gs vs W M hh A0 bb ε s2 x' v') x y) v ![k, l] :=
    mx_exch (fun p => mx_gs vs W M hh A0 bb ε s2 p.1 p.2) hΦ x v y k l
  rw [hEx]
  have hc0 : 0 < mx_c W v := by unfold mx_c; positivity
  have hcW1 : mx_c W v * (W ^ 2 + ‖v‖ ^ 2) = 1 := by unfold mx_c; exact inv_mul_cancel₀ (by positivity)
  have hcW : mx_c W v * W ^ 2 ≤ 1 := by nlinarith [mul_nonneg hc0.le (sq_nonneg ‖v‖)]
  have hrc : √(mx_c W v) ^ 2 = mx_c W v := Real.sq_sqrt hc0.le
  have htr : ‖v‖ * √(mx_c W v) ≤ 1 := by
    have h1 : (‖v‖ * √(mx_c W v)) ^ 2 ≤ 1 := by
      rw [mul_pow, hrc]; nlinarith [mul_nonneg hc0.le (sq_nonneg W)]
    nlinarith [h1, mul_nonneg (norm_nonneg v) (Real.sqrt_nonneg (mx_c W v))]
  have hLg0 : 0 ≤ 1 + Real.log (1 + 8 * hh / ε) := by
    linarith [mx_log_nonneg hε (ρ := 8 * hh) (by linarith)]
  have hΓ := mx_Gam_pos hW hvs M v
  have hP := mx_pw_pos hh A0 bb W hh0 hA hb hW v
  have hP4 := mx_pw_le_hh hh0 hA hb hW v
  have hEc : ContDiff ℝ (⊤ : ℕ∞) (mx_E vs W M) := by
    obtain ⟨Cf, hCf⟩ := mx_Ef_sym M
    rw [mx_E_eq_smul]
    exact (hCf vs W hW hvs).2.1.smul contDiff_id
  have hq : ContDiff ℝ (⊤ : ℕ∞) (mx_q hh A0 bb W) := by
    obtain ⟨Kq, hKq⟩ := mx_q_sym
    exact (hKq hh A0 bb W hW hW1 hA hb hh0).2.1
  -- the four pieces
  set f1 : Pos → ℝ := fun v' => fderiv ℝ (fun x' => mx_om hh A0 bb W x' v') x y with hf1d
  set g1 : Pos → ℝ := fun v' => inner ℝ (mx_G ε x) (mx_E vs W M v') with hg1d
  set f2 : Pos → ℝ := fun v' => mx_om hh A0 bb W x v' with hf2d
  set g2 : Pos → ℝ := fun v' => inner ℝ (mx_E vs W M v') (fderiv ℝ (mx_G ε) x y) with hg2d
  have hF : (fun v' => fderiv ℝ (fun x' => mx_gs vs W M hh A0 bb ε s2 x' v') x y) =
      fun v' => s2 * (f1 v' * g1 v' + f2 v' * g2 v') := by
    funext v'
    exact mx_gs_fderiv_x vs W M hh A0 bb ε s2 hε x v' y
  rw [hF]
  have hf2c : ContDiff ℝ (⊤ : ℕ∞) f2 := mx_h_contDiff.comp (contDiff_const.mul hq)
  have hg1c : ContDiff ℝ (⊤ : ℕ∞) g1 := contDiff_const.inner ℝ hEc
  have hg2c : ContDiff ℝ (⊤ : ℕ∞) g2 := hEc.inner ℝ contDiff_const
  have hf1c : ContDiff ℝ (⊤ : ℕ∞) f1 := by
    have hdh : ContDiff ℝ (⊤ : ℕ∞) (deriv mx_h) := (contDiff_infty_iff_deriv.mp mx_h_contDiff).2
    have e : f1 = fun v' => deriv mx_h (‖x‖ ^ 2 * mx_q hh A0 bb W v') *
        (2 * mx_q hh A0 bb W v' * inner ℝ x y) := by
      funext v'
      exact mx_om_fderiv_x hh A0 bb W x y v'
    rw [e]
    exact (hdh.comp (contDiff_const.mul hq)).mul ((contDiff_const.mul hq).mul contDiff_const)
  have hd2 := mx_d2_gen hf1c hf2c hg1c hg2c s2 hs2 v
  have hGx : ‖x‖ ≤ 8 * hh → ‖mx_G ε x‖ ≤ 1 + Real.log (1 + 8 * hh / ε) := fun hX8 =>
    (mx_G_norm hε x).trans (mx_log_le hε (by linarith) (Real.sqrt_nonneg _)
      (by linarith [mx_rho_le hε x]))
  have hUb : ‖x‖ ≤ 8 * hh → ‖fderiv ℝ (mx_G ε) x y‖ ≤
      4 * |C5| * (1 + Real.log (1 + 8 * hh / ε)) * ‖v‖ / (ε + ‖x‖) := by
    intro hX8
    have h1 := hC5 ε hε x
    have hlog : Real.log (1 + ‖x‖ / ε) ≤ 1 + Real.log (1 + 8 * hh / ε) :=
      mx_log_le hε (by linarith) (norm_nonneg x) (by linarith)
    have hL0 : 0 ≤ Real.log (1 + ‖x‖ / ε) := mx_log_nonneg hε (norm_nonneg x)
    have hL8 : 0 ≤ Real.log (1 + 8 * hh / ε) := mx_log_nonneg hε (by linarith)
    have h2 : C5 * (1 + Real.log (1 + ‖x‖ / ε)) / (ε + ‖x‖) ≤
        |C5| * (2 * (1 + Real.log (1 + 8 * hh / ε))) / (ε + ‖x‖) :=
      div_le_div_of_nonneg_right (mul_le_mul (le_abs_self C5) (by linarith) (by linarith)
        (abs_nonneg _)) (by positivity)
    calc ‖fderiv ℝ (mx_G ε) x y‖ ≤ ‖fderiv ℝ (mx_G ε) x‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (|C5| * (2 * (1 + Real.log (1 + 8 * hh / ε))) / (ε + ‖x‖)) * (2 * ‖v‖) :=
          mul_le_mul (h1.trans h2) hy (norm_nonneg _) (by positivity)
      _ = 4 * |C5| * (1 + Real.log (1 + 8 * hh / ε)) * ‖v‖ / (ε + ‖x‖) := by ring
  have hEb : ∀ j : ℕ, j ≤ 3 → ‖iteratedFDeriv ℝ j (mx_E vs W M) v‖ ≤
      |C3| * mx_Gam vs W M v * √(mx_c W v) ^ (j + 1) := fun j hj =>
    (hC3 vs W v hW hvs j hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C3) hΓ.le) (pow_nonneg (Real.sqrt_nonneg _) _))
  have hE2 : ‖iteratedFDeriv ℝ 2 (mx_E vs W M) v‖ ≤
      |C4| * mx_Gam vs W M v * ‖v‖ * mx_c W v ^ 2 :=
    (hC4 vs W v hW hvs).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self C4) hΓ.le) (norm_nonneg v)) (sq_nonneg _))
  have hGb : ‖x‖ ≤ 8 * hh → ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j g1 v‖ ≤
      (1 + Real.log (1 + 8 * hh / ε)) * (|C3| * mx_Gam vs W M v * √(mx_c W v) ^ (j + 1)) :=
    fun hX8 j hj => (mx_inner_iter (mx_G ε x) hEc v j).trans
      (mul_le_mul (hGx hX8) (hEb j (by omega)) (norm_nonneg _) hLg0)
  have hg2eq : g2 = fun v' => inner ℝ (fderiv ℝ (mx_G ε) x y) (mx_E vs W M v') := by
    funext v'
    exact (real_inner_comm _ _).symm
  have hKn : ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j g2 v‖ ≤
      ‖fderiv ℝ (mx_G ε) x y‖ * ‖iteratedFDeriv ℝ j (mx_E vs W M) v‖ := fun j _ => by
    rw [hg2eq]
    exact mx_inner_iter _ hEc v j
  have hFb : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i f1 v‖ ≤
      |C2| * ‖y‖ / mx_pw hh A0 bb W v * √(mx_c W v) ^ i *
        (if mx_pw hh A0 bb W v ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
    intro i hi
    refine (hC2 hh A0 bb W x y v hW hW1 hA hb hh0 i hi).trans ?_
    have hk : C2 * ‖y‖ / mx_pw hh A0 bb W v ≤ |C2| * ‖y‖ / mx_pw hh A0 bb W v :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C2) (norm_nonneg y))
        hP.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
      (pow_nonneg (Real.sqrt_nonneg _) i)) (by split_ifs <;> norm_num)
  have hHb : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i f2 v‖ ≤
      |C1| * √(mx_c W v) ^ i * (if ‖x‖ ≤ 2 * mx_pw hh A0 bb W v then 1 else 0) := by
    intro i hi
    refine (hC1 hh A0 bb W x v hW hW1 hA hb hh0 i (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C1)
      (pow_nonneg (Real.sqrt_nonneg _) i)) (by split_ifs <;> norm_num)
  have hzero : ‖x‖ < mx_pw hh A0 bb W v → ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
      iteratedFDeriv ℝ i f2 v = 0 := fun hXP i h1 h2 =>
    mx_om_zero_of_lt hh A0 bb W x v hW hW1 hA hb hh0 hXP i h1 (by omega)
  set Pw := mx_pw hh A0 bb W v with hPw
  set cc := mx_c W v with hcc
  set rr := √cc with hrr
  set Gm := mx_Gam vs W M v with hGm
  set Lg := 1 + Real.log (1 + 8 * hh / ε) with hLg
  set tt := ‖v‖ with htt
  set nY := ‖y‖ with hnYd
  set XX := ‖x‖ with hXX
  set UU := ‖fderiv ℝ (mx_G ε) x y‖ with hUU
  have hXX0 : 0 ≤ XX := norm_nonneg x
  obtain ⟨Cx, hCx⟩ : ∃ Cx : ℝ, Cx = 8 * |C2| * |C3| + 4 * |C1| * |C5| * (|C4| + 3 * |C3|) +
      4 * |C1| * |C4| * |C5| := ⟨_, rfl⟩
  have hCx0 : 0 ≤ Cx := by rw [hCx]; positivity
  have hCxA : 8 * |C2| * |C3| + 4 * |C1| * |C5| * (|C4| + 3 * |C3|) ≤ Cx := by
    rw [hCx]; have : 0 ≤ 4 * |C1| * |C4| * |C5| := by positivity
    linarith
  have hCxB : 4 * |C1| * |C4| * |C5| ≤ Cx := by
    rw [hCx]
    nlinarith [mul_nonneg (mul_nonneg (abs_nonneg C1) (abs_nonneg C5)) (abs_nonneg C3),
      mul_nonneg (abs_nonneg C2) (abs_nonneg C3)]
  have hpos1 : 0 ≤ Lg * Gm := mul_nonneg hLg0 hΓ.le
  have hTE : 0 ≤ tt ^ 2 * cc / W ^ 2 / (ε + XX) := by positivity
  have hcP : 0 ≤ cc / Pw := by positivity
  have hmain : ‖iteratedFDeriv ℝ 2 (fun v' => s2 * (f1 v' * g1 v' + f2 v' * g2 v')) v‖ ≤
      s2 * (Cx * Lg * Gm * (tt ^ 2 * cc / W ^ 2 / (ε + XX) * (if XX ≤ Pw then 1 else 0) +
        cc / Pw * (if XX ≤ 2 * Pw then 1 else 0))) := by
    refine hd2.trans (mul_le_mul_of_nonneg_left ?_ hs2)
    rcases lt_or_ge XX Pw with hXP | hPX
    · -- inner region ‖x‖ < pw
      have hI0 : (if XX ≤ Pw then (1:ℝ) else 0) = 1 := if_pos hXP.le
      have hI2 : (if XX ≤ 2 * Pw then (1:ℝ) else 0) = 1 := if_pos (by linarith)
      have hI1 : (if Pw ≤ XX ∧ XX ≤ 2 * Pw then (1:ℝ) else 0) = 0 :=
        ite_eq_right_iff.2 (fun h => absurd h.1 (not_le.2 hXP))
      have hX8 : XX ≤ 8 * hh := by linarith
      have hFz : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i f1 v‖ = 0 := fun i hi =>
        le_antisymm (by have := hFb i hi; rw [hI1, mul_zero] at this; exact this) (norm_nonneg _)
      have hFz0 : ‖f1 v‖ = 0 := by have := hFz 0 (by norm_num); rwa [norm_iteratedFDeriv_zero] at this
      have hz1 : iteratedFDeriv ℝ 1 f2 v = 0 := hzero hXP 1 le_rfl (by norm_num)
      have hz2 : iteratedFDeriv ℝ 2 f2 v = 0 := hzero hXP 2 (by norm_num) le_rfl
      have hH1z : ‖iteratedFDeriv ℝ 1 f2 v‖ = 0 := by rw [hz1, norm_zero]
      have hH2z : ‖iteratedFDeriv ℝ 2 f2 v‖ = 0 := by rw [hz2, norm_zero]
      have hH0 : ‖f2 v‖ ≤ |C1| := by
        have := hHb 0 (by norm_num); rw [hI2] at this; simpa [norm_iteratedFDeriv_zero] using this
      have hK2 : ‖iteratedFDeriv ℝ 2 g2 v‖ ≤ UU * (|C4| * Gm * tt * cc ^ 2) :=
        (hKn 2 le_rfl).trans (mul_le_mul_of_nonneg_left hE2 (norm_nonneg _))
      have hR := mx_a4_realB (a := |C1|) (e := |C4|) (f := |C5|) (Lg := Lg) (Γ := Gm) (t := tt)
        (c := cc) (W := W) (ε := ε) (X := XX) (H0 := ‖f2 v‖) (K2 := ‖iteratedFDeriv ℝ 2 g2 v‖)
        (U := UU) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) hLg0 hΓ.le (norm_nonneg v) hc0.le
        hcW hε hXX0 hW hH0 (norm_nonneg _) hK2 (norm_nonneg _) (hUb hX8)
      simp only [hFz0, hFz 1 (by norm_num), hFz 2 (by norm_num), hH1z, hH2z, mul_zero, zero_mul,
        add_zero, zero_add]
      rw [hI0, hI2]
      have hsub : 4 * |C1| * |C4| * |C5| * Lg * Gm * (tt ^ 2 * cc / W ^ 2 / (ε + XX)) ≤
          Cx * Lg * Gm * (tt ^ 2 * cc / W ^ 2 / (ε + XX) * 1 + cc / Pw * 1) := by
        calc 4 * |C1| * |C4| * |C5| * Lg * Gm * (tt ^ 2 * cc / W ^ 2 / (ε + XX))
            = (4 * |C1| * |C4| * |C5|) * (Lg * Gm * (tt ^ 2 * cc / W ^ 2 / (ε + XX))) := by ring
          _ ≤ Cx * (Lg * Gm * (tt ^ 2 * cc / W ^ 2 / (ε + XX))) :=
              mul_le_mul_of_nonneg_right hCxB (mul_nonneg hpos1 hTE)
          _ ≤ Cx * (Lg * Gm * (tt ^ 2 * cc / W ^ 2 / (ε + XX) * 1 + cc / Pw * 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [hcP]) hpos1) hCx0
          _ = Cx * Lg * Gm * (tt ^ 2 * cc / W ^ 2 / (ε + XX) * 1 + cc / Pw * 1) := by ring
      linarith [hR, hsub]
    · rcases le_or_gt XX (2 * Pw) with hX2 | hX2
      · -- annulus pw ≤ ‖x‖ ≤ 2pw
        have hI1 : (if Pw ≤ XX ∧ XX ≤ 2 * Pw then (1:ℝ) else 0) = 1 := if_pos ⟨hPX, hX2⟩
        have hI2 : (if XX ≤ 2 * Pw then (1:ℝ) else 0) = 1 := if_pos hX2
        have hX8 : XX ≤ 8 * hh := by linarith
        have hF0 : ‖f1 v‖ ≤ |C2| * nY / Pw := by
          have := hFb 0 (by norm_num); rw [hI1] at this; simpa [norm_iteratedFDeriv_zero] using this
        have hF1 : ‖iteratedFDeriv ℝ 1 f1 v‖ ≤ |C2| * nY / Pw * rr := by
          have := hFb 1 (by norm_num); rw [hI1] at this; simpa using this
        have hF2 : ‖iteratedFDeriv ℝ 2 f1 v‖ ≤ |C2| * nY / Pw * cc := by
          have := hFb 2 (by norm_num); rw [hI1, mul_one, hrc] at this; exact this
        have hG0 : ‖g1 v‖ ≤ Lg * (|C3| * Gm * rr) := by
          have := hGb hX8 0 (by norm_num); rw [norm_iteratedFDeriv_zero] at this; simpa using this
        have hG1 : ‖iteratedFDeriv ℝ 1 g1 v‖ ≤ Lg * (|C3| * Gm * rr ^ 2) := by
          have := hGb hX8 1 (by norm_num); simpa using this
        have hG2 : ‖iteratedFDeriv ℝ 2 g1 v‖ ≤ Lg * (|C3| * Gm * rr ^ 3) := by
          have := hGb hX8 2 (by norm_num); simpa using this
        have hH0 : ‖f2 v‖ ≤ |C1| := by
          have := hHb 0 (by norm_num); rw [hI2] at this; simpa [norm_iteratedFDeriv_zero] using this
        have hH1 : ‖iteratedFDeriv ℝ 1 f2 v‖ ≤ |C1| * rr := by
          have := hHb 1 (by norm_num); rw [hI2] at this; simpa using this
        have hH2 : ‖iteratedFDeriv ℝ 2 f2 v‖ ≤ |C1| * cc := by
          have := hHb 2 (by norm_num); rw [hI2, mul_one, hrc] at this; exact this
        have hE0 : ‖mx_E vs W M v‖ ≤ |C3| * Gm * rr := by
          have := hEb 0 (by norm_num); rw [norm_iteratedFDeriv_zero] at this; simpa using this
        have hE1 : ‖iteratedFDeriv ℝ 1 (mx_E vs W M) v‖ ≤ |C3| * Gm * rr ^ 2 := by
          have := hEb 1 (by norm_num); simpa using this
        have hK0 : ‖g2 v‖ ≤ UU * (|C3| * Gm * rr) := by
          have := hKn 0 (by norm_num); simp only [norm_iteratedFDeriv_zero] at this
          exact this.trans (mul_le_mul_of_nonneg_left hE0 (norm_nonneg _))
        have hK1 : ‖iteratedFDeriv ℝ 1 g2 v‖ ≤ UU * (|C3| * Gm * rr ^ 2) :=
          (hKn 1 (by norm_num)).trans (mul_le_mul_of_nonneg_left hE1 (norm_nonneg _))
        have hK2 : ‖iteratedFDeriv ℝ 2 g2 v‖ ≤ UU * (|C4| * Gm * tt * cc ^ 2) :=
          (hKn 2 le_rfl).trans (mul_le_mul_of_nonneg_left hE2 (norm_nonneg _))
        have hA := mx_a4_realA (a := |C1|) (b := |C2|) (d := |C3|) (e := |C4|) (f := |C5|)
          (Lg := Lg) (Γ := Gm) (t := tt) (r := rr) (P := Pw) (X := XX) (ε := ε) (nY := nY)
          (U := UU) (c := cc) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
          (abs_nonneg _) hLg0 hΓ.le (norm_nonneg v) (Real.sqrt_nonneg _) hrc htr hP hPX hε hXX0
          (norm_nonneg y) hy (hUb hX8) hF0 hF1 hF2 hG0 hG1 hG2 hH0 hH1 hH2 hK0 hK1 hK2
          (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
          (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
          (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        have hTE' : 0 ≤ tt ^ 2 * cc / W ^ 2 / (ε + XX) * (if XX ≤ Pw then 1 else 0) := by
          have := hTE; split_ifs <;> simp_all
        have hstep : (8 * |C2| * |C3| + 4 * |C1| * |C5| * (|C4| + 3 * |C3|)) * Lg * Gm * cc / Pw ≤
            Cx * Lg * Gm * (tt ^ 2 * cc / W ^ 2 / (ε + XX) * (if XX ≤ Pw then 1 else 0) + cc / Pw) := by
          calc (8 * |C2| * |C3| + 4 * |C1| * |C5| * (|C4| + 3 * |C3|)) * Lg * Gm * cc / Pw
              = (8 * |C2| * |C3| + 4 * |C1| * |C5| * (|C4| + 3 * |C3|)) * (Lg * Gm * (cc / Pw)) := by ring
            _ ≤ Cx * (Lg * Gm * (cc / Pw)) :=
                mul_le_mul_of_nonneg_right (hCxA.trans' (le_refl _)) (mul_nonneg hpos1 hcP)
            _ ≤ Cx * (Lg * Gm * (tt ^ 2 * cc / W ^ 2 / (ε + XX) * (if XX ≤ Pw then 1 else 0) + cc / Pw)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [hTE']) hpos1) hCx0
            _ = Cx * Lg * Gm * (tt ^ 2 * cc / W ^ 2 / (ε + XX) * (if XX ≤ Pw then 1 else 0) + cc / Pw) := by ring
        rw [hI2, mul_one]
        linarith [hA, hstep]
      · -- outside the support: all terms vanish
        have hI1 : (if Pw ≤ XX ∧ XX ≤ 2 * Pw then (1:ℝ) else 0) = 0 :=
          if_neg (fun h => absurd h.2 (not_le.2 hX2))
        have hI2 : (if XX ≤ 2 * Pw then (1:ℝ) else 0) = 0 := if_neg (not_le.2 hX2)
        have hFz : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i f1 v‖ = 0 := fun i hi =>
          le_antisymm (by have := hFb i hi; rw [hI1, mul_zero] at this; exact this) (norm_nonneg _)
        have hHz : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i f2 v‖ = 0 := fun i hi =>
          le_antisymm (by have := hHb i hi; rw [hI2, mul_zero] at this; exact this) (norm_nonneg _)
        have hFz0 : ‖f1 v‖ = 0 := by have := hFz 0 (by norm_num); rwa [norm_iteratedFDeriv_zero] at this
        have hHz0 : ‖f2 v‖ = 0 := by have := hHz 0 (by norm_num); rwa [norm_iteratedFDeriv_zero] at this
        refine le_trans (le_of_eq (b := (0:ℝ)) ?_) ?_
        · simp only [hFz0, hFz 1 (by norm_num), hFz 2 (by norm_num), hHz0, hHz 1 (by norm_num),
            hHz 2 (by norm_num), mul_zero, zero_mul, add_zero, zero_add]
        · rw [hI2]
          positivity
  refine (mx_d2_apply_le _ v k l).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmain (norm_nonneg k))
    (norm_nonneg l)).trans (le_of_eq ?_)
  rw [hCx]
  ring

end ChaosF.Proofs
