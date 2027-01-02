module

public import VPFPChaos.Tracking.H4.Close.WBr2

/-!
# H4 weight: exact identity for the bracket of the regularised weight

The bracket `trkH4c_bracket q σ b w` for `w = trkH4c_wR` splits into a time term
`q λ' 𝔥_R`, a transport-and-drift term per particle, a `σ`-term, and a kinetic term.
The interaction forces cancel exactly between the spatial transport and the drift.

Main declarations: `trkH4w_logv_fun`, `trkH4w_grad_norm_sq`, `trkH4w_sigma_term`,
`trkH4w_pair_term`, `trkH4w_bracket_eq`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set InnerProductSpace
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.S2

/-- The logarithm of the weight in the velocity of particle `i`, as a function of `v`. -/
lemma trkH4w_logv_fun (φ : Pos → ℝ) (m : ℝ) (N q : ℕ) (lam0 s : ℝ) {n : ℕ}
    (z : Fin n → Phase) (i : Fin n) :
    (fun v : Pos => Real.log (trkH4c_wR φ m N q n lam0 s (Function.update z i ((z i).1, v))))
      = fun v => ((q : ℝ) * trkH4c_lamExt lam0 s)
          * trkH4w_HG (trkH4c_gR φ N) (2 / (N : ℝ)) (Function.update z i ((z i).1, v))
          + Real.log (trkH4_Wcal m q n z) := by
  funext v
  exact trkH4w_log_v φ m N q lam0 s z i v

/-- The squared `v_i`-gradient of `log w` is `(2 q λ)² |v_i|²`. -/
lemma trkH4w_grad_norm_sq (φ : Pos → ℝ) (m : ℝ) (N q : ℕ) (lam0 s : ℝ) {n : ℕ}
    (z : Fin n → Phase) (i : Fin n) :
    ‖gradient (fun v : Pos =>
        Real.log (trkH4c_wR φ m N q n lam0 s (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
      = (2 * ((q : ℝ) * trkH4c_lamExt lam0 s)) ^ 2 * ‖(z i).2‖ ^ 2 := by
  rw [trkH4w_logv_fun, trkH4w_v_gradient, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The `σ`-term of the bracket in particle `i`: `4 q λ² |v_i|² - 6 (q-2) λ`. -/
lemma trkH4w_sigma_term (φ : Pos → ℝ) (m : ℝ) (N q : ℕ) (hq : (q : ℝ) ≠ 0) (lam0 s : ℝ)
    {n : ℕ} (z : Fin n → Phase) (i : Fin n) :
    ‖gradient (fun v : Pos =>
        Real.log (trkH4c_wR φ m N q n lam0 s (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2
          / (q : ℝ)
      - (((q : ℝ) - 2) / (q : ℝ)) * Laplacian.laplacian (fun v : Pos =>
          Real.log (trkH4c_wR φ m N q n lam0 s (Function.update z i ((z i).1, v)))) (z i).2
      = 4 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ‖(z i).2‖ ^ 2
          - 6 * ((q : ℝ) - 2) * trkH4c_lamExt lam0 s := by
  rw [trkH4w_grad_norm_sq, trkH4w_logv_fun, trkH4w_v_laplacian]
  field_simp
  ring

/-- Spatial transport plus velocity drift of particle `i`, divided by `w`. -/
lemma trkH4w_pair_term (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ) (m : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (q : ℕ) (T : ℝ) (E : ℝ → Pos → Pos) (lam0 s : ℝ) {n : ℕ} (z : Fin n → Phase) (i : Fin n) :
    (inner ℝ (z i).2 (gradient (fun x : Pos =>
        trkH4c_wR φ m N q n lam0 s (Function.update z i (x, (z i).2))) (z i).1)
      + inner ℝ (trkH4c_driftR φ N T E n s z i) (gradient (fun v : Pos =>
        trkH4c_wR φ m N q n lam0 s (Function.update z i ((z i).1, v))) (z i).2))
      / trkH4c_wR φ m N q n lam0 s z
    = inner ℝ (z i).2 (gradient (fun x : Pos =>
          trkH4_Wcal m q n (Function.update z i (x, (z i).2))) (z i).1)
          / trkH4_Wcal m q n z
      + 2 * ((q : ℝ) * trkH4c_lamExt lam0 s)
          * inner ℝ (E (trkS2_clamp 0 T s) (z i).1) (z i).2 := by
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [add_div, trkH4w_x_term φ hφ m N hN q lam0 s z i (z i).2,
    trkH4w_v_term φ m N q lam0 s (trkH4c_driftR φ N T E n s z i) z i,
    trkH4w_drift_inner φ T E N s z i (z i).2, real_inner_smul_left]
  ring

/-- The bracket of the regularised weight, split into its four parts. -/
lemma trkH4w_bracket_eq (φ : Pos → ℝ) (hφ : trkH4_Mollifier φ) (m : ℝ) (N : ℕ) (hN : 2 ≤ N)
    (q : ℕ) (hq : (q : ℝ) ≠ 0) (lam0 : ℝ) (hl : 0 < lam0) (T σ : ℝ) (E : ℝ → Pos → Pos)
    {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (z : Fin n → Phase) :
    trkH4c_bracket q σ (trkH4c_driftR φ N T E n) (trkH4c_wR φ m N q n lam0) s z
      = (q : ℝ) * (-64 * (trkH4c_lamExt lam0 s) ^ 2 * trkH4c_HkR φ N n z)
        + ∑ i : Fin n, (inner ℝ (z i).2 (gradient (fun x : Pos =>
              trkH4_Wcal m q n (Function.update z i (x, (z i).2))) (z i).1)
              / trkH4_Wcal m q n z
            + 2 * ((q : ℝ) * trkH4c_lamExt lam0 s)
              * inner ℝ (E (trkS2_clamp 0 T s) (z i).1) (z i).2)
        + σ * ∑ i : Fin n, (4 * (q : ℝ) * (trkH4c_lamExt lam0 s) ^ 2 * ‖(z i).2‖ ^ 2
            - 6 * ((q : ℝ) - 2) * trkH4c_lamExt lam0 s)
        + 1 / (2 * (q : ℝ)) * ∑ i : Fin n, (2 * ((q : ℝ) * trkH4c_lamExt lam0 s)) ^ 2
            * ‖(z i).2‖ ^ 2 := by
  unfold trkH4c_bracket
  rw [add_div, Finset.sum_div, Finset.sum_congr rfl
      (fun i _ => trkH4w_pair_term φ hφ m N hN q T E lam0 s z i),
    trkH4w_time_ratio φ m N q lam0 hl hs z,
    Finset.sum_congr rfl (fun i _ => trkH4w_sigma_term φ m N q hq lam0 s z i),
    Finset.sum_congr rfl (fun i _ => trkH4w_grad_norm_sq φ m N q lam0 s z i)]

end VPFPChaos.Tracking.H4.Close
