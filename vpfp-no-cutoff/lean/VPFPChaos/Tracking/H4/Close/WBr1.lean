module

public import VPFPChaos.Tracking.H4.Close.WLam
public import VPFPChaos.Tracking.H4.Close.WH1
public import VPFPChaos.Tracking.H4.H4WeightDeriv
public import VPFPChaos.Tracking.H4.H4WcalBracket
public import VPFPChaos.Tracking.Support.SupportWeights

/-!
# H4 weight: calculus of the regularised weight `w`

For `w = exp(q λ 𝔥_R) 𝒲` we compute the quantities of the bracket: the time derivative,
the ratios `⟨v_i, ∇_{x_i} w⟩ / w` and `∇_{v_i} log w`, and `Δ_{v_i} log w`.

Main declarations: `trkH4w_wR_eq`, `trkH4w_v_grad_w`, `trkH4w_log_v`, `trkH4w_x_ratio`,
`trkH4w_time_ratio`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set InnerProductSpace
open VPFPChaos.Tracking.Interface

lemma trkH4w_Wcal_pos (m : ℝ) (q k : ℕ) (z : Fin k → Phase) : 0 < trkH4_Wcal m q k z :=
  VPFPChaos.Tracking.Support.trkSupport_trkH4_Wcal_pos m q k z

/-- The weight in terms of the generic energy. -/
lemma trkH4w_wR_eq (φ : Pos → ℝ) (m : ℝ) (N q : ℕ) (lam0 s : ℝ) {k : ℕ}
    (z : Fin k → Phase) :
    trkH4c_wR φ m N q k lam0 s z
      = Real.exp (((q : ℝ) * trkH4c_lamExt lam0 s)
          * trkH4w_HG (trkH4c_gR φ N) (2 / (N : ℝ)) z) * trkH4_Wcal m q k z := by
  unfold trkH4c_wR trkH4c_HkR trkH4w_HG
  rw [mul_assoc]

/-- The `v_i`-gradient of the weight is `w` times `2 q λ v_i`. -/
lemma trkH4w_v_grad_w (φ : Pos → ℝ) (m : ℝ) (N q : ℕ) (lam0 s : ℝ) {k : ℕ}
    (z : Fin k → Phase) (i : Fin k) :
    gradient (fun v : Pos => trkH4c_wR φ m N q k lam0 s (Function.update z i ((z i).1, v)))
        (z i).2
      = (trkH4c_wR φ m N q k lam0 s z) • ((2 * ((q : ℝ) * trkH4c_lamExt lam0 s)) • (z i).2) := by
  have hfun : (fun v : Pos => trkH4c_wR φ m N q k lam0 s (Function.update z i ((z i).1, v)))
      = fun v => Real.exp (((q : ℝ) * trkH4c_lamExt lam0 s)
          * trkH4w_HG (trkH4c_gR φ N) (2 / (N : ℝ)) (Function.update z i ((z i).1, v)) + 0)
          * trkH4_Wcal m q k z := by
    funext v
    rw [trkH4w_wR_eq, trkH4_Wcal_v_update, add_zero]
  rw [hfun]
  have hV := trkH4w_v_hasFDerivAt (trkH4c_gR φ N) ((q : ℝ) * trkH4c_lamExt lam0 s) 0
    (2 / (N : ℝ)) z i
  have hM := (hV.exp).mul_const (trkH4_Wcal m q k z)
  unfold gradient
  rw [hM.fderiv, LinearIsometryEquiv.symm_apply_eq]
  ext u
  rw [InnerProductSpace.toDual_apply_apply, trkH4w_wR_eq]
  simp [innerSL_apply_apply, Prod.mk.eta, Function.update_eq_self, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- The logarithm of the weight in the velocity `v_i`. -/
lemma trkH4w_log_v (φ : Pos → ℝ) (m : ℝ) (N q : ℕ) (lam0 s : ℝ) {k : ℕ}
    (z : Fin k → Phase) (i : Fin k) (v : Pos) :
    Real.log (trkH4c_wR φ m N q k lam0 s (Function.update z i ((z i).1, v)))
      = ((q : ℝ) * trkH4c_lamExt lam0 s) * trkH4w_HG (trkH4c_gR φ N) (2 / (N : ℝ))
          (Function.update z i ((z i).1, v)) + Real.log (trkH4_Wcal m q k z) := by
  rw [trkH4w_wR_eq, trkH4_Wcal_v_update, Real.log_mul (Real.exp_pos _).ne'
    (trkH4w_Wcal_pos m q k z).ne', Real.log_exp]

/-- The time derivative of the weight, divided by the weight: `q λ' 𝔥_R`. -/
lemma trkH4w_time_ratio (φ : Pos → ℝ) (m : ℝ) (N q : ℕ) (lam0 : ℝ) (hl : 0 < lam0)
    {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (z : Fin k → Phase) :
    fderiv ℝ (fun r : ℝ => trkH4c_wR φ m N q k lam0 r z) s 1
        / trkH4c_wR φ m N q k lam0 s z
      = (q : ℝ) * (-64 * (trkH4c_lamExt lam0 s) ^ 2 * trkH4c_HkR φ N k z) := by
  have hl' := trkH4w_lam_hasDerivAt hl hs
  have h1 : HasDerivAt (fun r : ℝ => (q : ℝ) * (trkH4c_lamExt lam0 r * trkH4c_HkR φ N k z))
      ((q : ℝ) * (-64 * (trkH4c_lamExt lam0 s) ^ 2 * trkH4c_HkR φ N k z)) s :=
    (hl'.mul_const (trkH4c_HkR φ N k z)).const_mul (q : ℝ)
  have hF := (h1.exp).mul_const (trkH4_Wcal m q k z)
  have hW := trkH4w_Wcal_pos m q k z
  have hE := Real.exp_pos ((q : ℝ) * (trkH4c_lamExt lam0 s * trkH4c_HkR φ N k z))
  unfold trkH4c_wR
  rw [fderiv_apply_one_eq_deriv, hF.deriv]
  field_simp

end VPFPChaos.Tracking.H4.Close
