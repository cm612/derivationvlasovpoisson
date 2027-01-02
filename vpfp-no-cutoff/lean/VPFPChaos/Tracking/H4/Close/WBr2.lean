module

public import VPFPChaos.Tracking.H4.Close.WBr1
public import VPFPChaos.Tracking.H4.Close.WG2
public import VPFPChaos.Tracking.H4.Close.WH1
public import VPFPChaos.Tracking.H4.H4WeightDeriv

/-!
# H4 weight: per-particle transport terms of the bracket

For the regularised weight `w = exp(q λ 𝔥_R) 𝒲`, the `x_i`-transport term divided by `w`
equals the `𝒲`-transport term plus `q λ (2/N) ⟨D_i, v_i⟩`, where `D_i` is the interaction
sum of gradients. The `v_i`-drift term divided by `w` is `2 q λ ⟨b_i, v_i⟩`, and the
interaction part of `b_i` cancels the `D_i` term exactly.

Main declarations: `trkH4w_x_term`, `trkH4w_v_term`, `trkH4w_drift_inner`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set InnerProductSpace
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.S2

/-- Interaction sum of gradients of `g_R` felt by particle `i`. -/
noncomputable def trkH4w_D (φ : Pos → ℝ) (N : ℕ) {n : ℕ} (z : Fin n → Phase) (i : Fin n) : Pos :=
  ∑ j ∈ Finset.univ.erase i, gradient (trkH4c_gR φ N) ((z i).1 - (z j).1)

/-- Transport term of the weight in the position of particle `i`, divided by `w`. -/
lemma trkH4w_x_term (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ) (m : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (q : ℕ) (lam0 s : ℝ) {n : ℕ} (z : Fin n → Phase) (i : Fin n) (v : Pos) :
    inner ℝ v (gradient (fun x : Pos =>
        trkH4c_wR φ m N q n lam0 s (Function.update z i (x, (z i).2))) (z i).1)
        / trkH4c_wR φ m N q n lam0 s z
      = inner ℝ v (gradient (fun x : Pos =>
          trkH4_Wcal m q n (Function.update z i (x, (z i).2))) (z i).1)
          / trkH4_Wcal m q n z
        + ((q : ℝ) * trkH4c_lamExt lam0 s) * inner ℝ ((2 / (N : ℝ)) • trkH4w_D φ N z i) v := by
  have hG : ContDiff ℝ (⊤ : ℕ∞) (trkH4c_gR φ N) := trkH4w_gR_contDiff hφ hN
  have hev := trkH4w_gR_even hφ hN
  have hd : Differentiable ℝ (trkH4c_gR φ N) := hG.differentiable (by simp)
  have hodd : ∀ y : Pos, gradient (trkH4c_gR φ N) (-y) = -gradient (trkH4c_gR φ N) y :=
    fun y => trkH4w_gradient_neg hd hev y
  have hH := trkH4w_HG_x_hasFDerivAt hG hodd (2 / (N : ℝ)) z i
  have hW := trkH4_Wcal_x_hasFDerivAt m q z i
  have hfun : (fun x : Pos => trkH4c_wR φ m N q n lam0 s (Function.update z i (x, (z i).2)))
      = fun x => Real.exp (((q : ℝ) * trkH4c_lamExt lam0 s)
          * trkH4w_HG (trkH4c_gR φ N) (2 / (N : ℝ)) (Function.update z i (x, (z i).2)))
          * trkH4_Wcal m q n (Function.update z i (x, (z i).2)) := by
    funext x
    rw [trkH4w_wR_eq]
  have hH' : HasFDerivAt (fun y : Pos => trkH4w_HG (trkH4c_gR φ N) (2 / (N : ℝ))
      (Function.update z i (y, (z i).2)))
      (innerSL ℝ ((2 / (N : ℝ)) • trkH4w_D φ N z i)) (z i).1 := hH
  have hE := (hH'.const_mul ((q : ℝ) * trkH4c_lamExt lam0 s)).exp
  have hF : HasFDerivAt (fun x : Pos => Real.exp (((q : ℝ) * trkH4c_lamExt lam0 s)
      * trkH4w_HG (trkH4c_gR φ N) (2 / (N : ℝ)) (Function.update z i (x, (z i).2)))
      * trkH4_Wcal m q n (Function.update z i (x, (z i).2))) _ (z i).1 := hE.mul hW
  rw [hfun, trkH4w_wR_eq, inner_gradient_right, hF.fderiv, inner_gradient_right, hW.fderiv]
  have hWz : trkH4_Wcal m q n z = (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2)
      * trkH4_WcalOther m q z i := by
    have h := trkH4_Wcal_update_eq m q z i (z i).1
    simpa [Function.update_eq_self] using h
  have hne : (1 + ‖(z i).1‖ ^ 2) ≠ 0 := by positivity
  have hWO : trkH4_WcalOther m q z i ≠ 0 := by
    unfold trkH4_WcalOther
    exact Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  have hpw : (1 + ‖(z i).1‖ ^ 2) ^ (m * ((q : ℝ) - 1) / 2) ≠ 0 := by positivity
  simp [innerSL_apply_apply, real_inner_smul_left, Prod.mk.eta, Function.update_eq_self]
  rw [hWz, Real.rpow_sub_one hne]
  field_simp

/-- Velocity-drift term of the bracket in particle `i`, divided by `w`: `2 q λ ⟨b_i, v_i⟩`. -/
lemma trkH4w_v_term (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (q : ℕ) (lam0 s : ℝ) (E0 : Pos)
    {n : ℕ} (z : Fin n → Phase) (i : Fin n) :
    inner ℝ E0 (gradient (fun v : Pos =>
        trkH4c_wR φ m N q n lam0 s (Function.update z i ((z i).1, v))) (z i).2)
        / trkH4c_wR φ m N q n lam0 s z
      = (2 * ((q : ℝ) * trkH4c_lamExt lam0 s)) * inner ℝ E0 (z i).2 := by
  have hg := trkH4w_v_grad_w φ m N q lam0 s z i
  have hpos : 0 < trkH4c_wR φ m N q n lam0 s z := by
    rw [trkH4w_wR_eq]
    exact mul_pos (Real.exp_pos _) (trkH4w_Wcal_pos m q n z)
  rw [hg, real_inner_smul_right, real_inner_smul_right]
  field_simp

/-- The interaction part of the drift paired with `v_i`. -/
lemma trkH4w_drift_inner (φ : Pos → ℝ) (T : ℝ) (E : ℝ → Pos → Pos) (N : ℕ) {n : ℕ}
    (s : ℝ) (z : Fin n → Phase) (i : Fin n) (v : Pos) :
    inner ℝ (trkH4c_driftR φ N T E n s z i) v
      = inner ℝ (E (trkS2_clamp 0 T s) (z i).1) v
        - (N : ℝ)⁻¹ * inner ℝ (trkH4w_D φ N z i) v := by
  have hsum : ∑ j ∈ Finset.univ.erase i, trkH4c_AR φ N ((z i).1 - (z j).1)
      = -trkH4w_D φ N z i := by
    unfold trkH4w_D trkH4c_AR
    rw [← Finset.sum_neg_distrib]
  unfold trkH4c_driftR
  rw [hsum, inner_add_left, inner_smul_left, inner_neg_left]
  simp [inner_neg_left]
  ring

end VPFPChaos.Tracking.H4.Close
