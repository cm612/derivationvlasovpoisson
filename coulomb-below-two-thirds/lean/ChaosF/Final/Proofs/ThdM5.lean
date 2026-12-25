module

public import ChaosF.Final.Proofs.ThdM4
public import ChaosF.Final.Proofs.ThdD
public import ChaosF.Final.Proofs.ThdH4

/-! # Thermal Hessian bound, step M5: the auxiliary function `H` and the Lipschitz bound of `g_z(0)`.

For a reference characteristic `phi` from `z` with direction `e`:
* `g_z(u) = l'(u,phi_u z)(0,(e,0))`, `a_z(u) = l'(u,phi_u z)(0,(0,e))`, `Phi_z(u) = <E_u(x_u), e>`;
* `H_z(u) = (T-u)(g_z(u) - gamma Phi_z(u)) - a_z(u)`, with `H_z' = (T-u) Q_z(u) + gamma Phi_z(u)`,
  `Q_z = <S, DE e> + gamma D` (`S = score - gamma v`);
* `Q_z - Q_{z'}`, `H'_z - H'_{z'}`, `a_z - a_{z'}` are Lipschitz in `z` (flow, `thd_A_lip`, `thd_DE_lip`, `thd_DD_lip`);
* the mean value inequality for `H_z - H_{z'}` on `[0,T]` gives `|g_z(0) - g_{z'}(0)| <= thdKG |e| |z - z'|`. -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ}

/-- `Q_s(w) e = <S_s(w), DE_s(w.1) e> + gamma D_s(w.1) e`. -/
noncomputable def thdQ (γ : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) (w : Phase) (e : Pos) : ℝ :=
  inner ℝ (thdS (γ := γ) f s w) (fderiv ℝ (E f s) w.1 e) + γ * thdDD f s w.1 e

/-- The auxiliary function `H_z(u) = (T-u)(g_z(u) - gamma Phi_z(u)) - a_z(u)`. -/
noncomputable def thdHf (γ T : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (z : Phase) (e : Pos) (u : ℝ) : ℝ :=
  (T - u) * (fderiv ℝ (ChaosF.Proofs.flhL f) (u, φ u 0 z) (0, (e, 0))
      - γ * inner ℝ (E f u (φ u 0 z).1) e)
    - fderiv ℝ (ChaosF.Proofs.flhL f) (u, φ u 0 z) (0, (0, e))

/-- The constant `Lam = exp((1+C) T)` of the flow. -/
noncomputable def thdFlowK (C T : ℝ) : ℝ := Real.exp ((1 + C) * T)

/-- The constant of the Lipschitz bound of `g_z(0)`. -/
noncomputable def thdKG (γ T C c : ℝ) : ℝ :=
  (2 * ((C + |γ|) * thdFlowK C T) + T * (T * (2 * C ^ 2 * thdFlowK C T + |γ| * thdKD C c * thdFlowK C T)
    + |γ| * (C * thdFlowK C T))) / T + |γ| * C

/-- The flow is `Lam`-Lipschitz in the phase on `[0, T]`. -/
lemma thd_flow_Lam (hf : ThermalData γ T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s : ℝ} (hs : s ∈ Icc 0 T) (z z' : Phase) :
    ‖φ s 0 z - φ s 0 z'‖ ≤ thdFlowK C T * ‖z - z'‖ := by
  have h0 : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  have hsw : s ∈ paddedWindow T pad := ⟨by linarith [hs.1, hf.pad_pos], by linarith [hs.2, hf.pad_pos]⟩
  have h := thd_fl_phase_lip (FlowData.of_thermal hf) hφ h0 hsw z z'
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  unfold thdFlowK
  apply Real.exp_le_exp.2
  apply mul_le_mul_of_nonneg_left _ (by linarith [hf.C_pos])
  rw [abs_of_nonneg (by linarith [hs.1] : (0:ℝ) ≤ s - 0)]
  linarith [hs.2]

/-- The score is Lipschitz: `|score w - score w'| <= (C + |gamma|) |w - w'|`. -/
lemma thd_score_sub (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (w w' : Phase) :
    ‖score f s w - score f s w'‖ ≤ (C + |γ|) * ‖w - w'‖ := by
  have hA := thd_A_lip hf hs w w'
  have hsnd := thd_snd_sub_le w w'
  have hsplit : score f s w - score f s w' = ((score f s w - γ • w.2) - (score f s w' - γ • w'.2))
      + γ • (w.2 - w'.2) := by
    rw [smul_sub]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h2 : |γ| * ‖w.2 - w'.2‖ ≤ |γ| * ‖w - w'‖ := mul_le_mul_of_nonneg_left hsnd (abs_nonneg γ)
  have hC := hf.C_pos.le
  nlinarith [hA, h2]

/-- The Lipschitz bound of `Q` in the phase variable along the flow. -/
lemma thd_Q_sub (hf : ThermalData γ T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s : ℝ} (hs : s ∈ Icc 0 T) (z z' : Phase) (e : Pos) :
    |thdQ γ f s (φ s 0 z) e - thdQ γ f s (φ s 0 z') e|
      ≤ (2 * C ^ 2 * thdFlowK C T + |γ| * thdKD C c * thdFlowK C T) * ‖e‖ * ‖z - z'‖ := by
  have hsw : s ∈ paddedWindow T pad := ⟨by linarith [hs.1, hf.pad_pos], by linarith [hs.2, hf.pad_pos]⟩
  set w := φ s 0 z with hw
  set w' := φ s 0 z' with hw'
  have hwd := thd_flow_Lam hf hφ hs z z'
  rw [← hw, ← hw'] at hwd
  have hC := hf.C_pos.le
  have hΛ : 0 ≤ thdFlowK C T := (Real.exp_pos _).le
  have hX : 0 ≤ ‖z - z'‖ := norm_nonneg _
  have hE : 0 ≤ ‖e‖ := norm_nonneg _
  -- the difference of the position
  have hxx : ‖w.1 - w'.1‖ ≤ thdFlowK C T * ‖z - z'‖ := by
    have : ‖w.1 - w'.1‖ ≤ ‖w - w'‖ := by rw [← Prod.fst_sub]; exact norm_fst_le _
    linarith
  have hS1 : ‖thdS (γ := γ) f s w - thdS (γ := γ) f s w'‖ ≤ C * (thdFlowK C T * ‖z - z'‖) :=
    (thd_A_lip hf hsw w w').trans (mul_le_mul_of_nonneg_left hwd hC)
  have hS2 : ‖thdS (γ := γ) f s w'‖ ≤ C := thd_A_bound hf hsw w'
  have hDE1 : ‖fderiv ℝ (E f s) w.1 e‖ ≤ C * ‖e‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (thd_DE_bound hf hsw w.1) hE)
  have hDE2 : ‖(fderiv ℝ (E f s) w.1 - fderiv ℝ (E f s) w'.1) e‖ ≤ (C * (thdFlowK C T * ‖z - z'‖)) * ‖e‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right ((thd_DE_lip hf hsw w.1 w'.1).trans
      (mul_le_mul_of_nonneg_left hxx hC)) hE
  have hKD0 : 0 ≤ thdKD C c := by
    unfold thdKD
    exact mul_nonneg (mul_nonneg hC (by positivity)) (mul_nonneg (thd_k_M_nonneg c) (thd_k_B0_nonneg c))
  have hDD : ‖thdDD f s w.1 e - thdDD f s w'.1 e‖ ≤ thdKD C c * ‖e‖ * (thdFlowK C T * ‖z - z'‖) :=
    (thd_DD_lip hf hsw w.1 w'.1 e).trans (mul_le_mul_of_nonneg_left hxx (mul_nonneg hKD0 hE))
  have hdiff : thdQ γ f s w e - thdQ γ f s w' e
      = inner ℝ (thdS (γ := γ) f s w - thdS (γ := γ) f s w') (fderiv ℝ (E f s) w.1 e)
        + inner ℝ (thdS (γ := γ) f s w') ((fderiv ℝ (E f s) w.1 - fderiv ℝ (E f s) w'.1) e)
        + γ * (thdDD f s w.1 e - thdDD f s w'.1 e) := by
    unfold thdQ
    simp [inner_sub_left, inner_sub_right] <;> ring
  rw [hdiff]
  have i1 : |inner ℝ (thdS (γ := γ) f s w - thdS (γ := γ) f s w') (fderiv ℝ (E f s) w.1 e)|
      ≤ (C * (thdFlowK C T * ‖z - z'‖)) * (C * ‖e‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hS1 hDE1 (norm_nonneg _) (by positivity))
  have i2 : |inner ℝ (thdS (γ := γ) f s w') ((fderiv ℝ (E f s) w.1 - fderiv ℝ (E f s) w'.1) e)|
      ≤ C * ((C * (thdFlowK C T * ‖z - z'‖)) * ‖e‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hS2 hDE2 (norm_nonneg _) hC)
  have i3 : |γ * (thdDD f s w.1 e - thdDD f s w'.1 e)| ≤ |γ| * (thdKD C c * ‖e‖ * (thdFlowK C T * ‖z - z'‖)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hDD) (abs_nonneg γ)
  have htri := abs_add_three (inner ℝ (thdS (γ := γ) f s w - thdS (γ := γ) f s w') (fderiv ℝ (E f s) w.1 e))
    (inner ℝ (thdS (γ := γ) f s w') ((fderiv ℝ (E f s) w.1 - fderiv ℝ (E f s) w'.1) e))
    (γ * (thdDD f s w.1 e - thdDD f s w'.1 e))
  nlinarith [htri, i1, i2, i3]

/-- The Lipschitz bound of `Phi_z(s) = <E_s(x_s), e>` along the flow. -/
lemma thd_Phi_sub (hf : ThermalData γ T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s : ℝ} (hs : s ∈ Icc 0 T) (z z' : Phase) (e : Pos) :
    |inner ℝ (E f s (φ s 0 z).1) e - inner ℝ (E f s (φ s 0 z').1) e|
      ≤ C * thdFlowK C T * ‖e‖ * ‖z - z'‖ := by
  have hsw : s ∈ paddedWindow T pad := ⟨by linarith [hs.1, hf.pad_pos], by linarith [hs.2, hf.pad_pos]⟩
  have hC := hf.C_pos.le
  have hwd := thd_flow_Lam hf hφ hs z z'
  have hxx : ‖(φ s 0 z).1 - (φ s 0 z').1‖ ≤ thdFlowK C T * ‖z - z'‖ := by
    have : ‖(φ s 0 z).1 - (φ s 0 z').1‖ ≤ ‖φ s 0 z - φ s 0 z'‖ := by
      rw [← Prod.fst_sub]; exact norm_fst_le _
    linarith
  have hfl := thd_fl_hEL (FlowData.of_thermal hf) s hsw
  rw [← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 : ‖E f s (φ s 0 z).1 - E f s (φ s 0 z').1‖ ≤ C * (thdFlowK C T * ‖z - z'‖) :=
    (hfl _ _).trans (mul_le_mul_of_nonneg_left hxx hC)
  have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg e)
  nlinarith [h2]

/-- The Lipschitz bound of `H'`: `|H'_z(s) - H'_{z'}(s)| <= MH |e| |z - z'|`. -/
lemma thd_H'_sub (hf : ThermalData γ T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s : ℝ} (hs : s ∈ Icc 0 T) (z z' : Phase) (e : Pos) :
    |((T - s) * thdQ γ f s (φ s 0 z) e + γ * inner ℝ (E f s (φ s 0 z).1) e)
      - ((T - s) * thdQ γ f s (φ s 0 z') e + γ * inner ℝ (E f s (φ s 0 z').1) e)|
      ≤ (T * (2 * C ^ 2 * thdFlowK C T + |γ| * thdKD C c * thdFlowK C T) + |γ| * (C * thdFlowK C T))
        * ‖e‖ * ‖z - z'‖ := by
  have hQ := thd_Q_sub hf hφ hs z z' e
  have hP := thd_Phi_sub hf hφ hs z z' e
  have hTs : |T - s| ≤ T := by
    rw [abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
  have hsplit : ((T - s) * thdQ γ f s (φ s 0 z) e + γ * inner ℝ (E f s (φ s 0 z).1) e)
      - ((T - s) * thdQ γ f s (φ s 0 z') e + γ * inner ℝ (E f s (φ s 0 z').1) e)
      = (T - s) * (thdQ γ f s (φ s 0 z) e - thdQ γ f s (φ s 0 z') e)
        + γ * (inner ℝ (E f s (φ s 0 z).1) e - inner ℝ (E f s (φ s 0 z').1) e) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hT0 : 0 ≤ T := by linarith [hs.1, hs.2]
  have hA : |T - s| * |thdQ γ f s (φ s 0 z) e - thdQ γ f s (φ s 0 z') e|
      ≤ T * ((2 * C ^ 2 * thdFlowK C T + |γ| * thdKD C c * thdFlowK C T) * ‖e‖ * ‖z - z'‖) :=
    mul_le_mul hTs hQ (abs_nonneg _) hT0
  have hB : |γ| * |inner ℝ (E f s (φ s 0 z).1) e - inner ℝ (E f s (φ s 0 z').1) e|
      ≤ |γ| * (C * thdFlowK C T * ‖e‖ * ‖z - z'‖) := mul_le_mul_of_nonneg_left hP (abs_nonneg γ)
  nlinarith [hA, hB]

/-- The lower-order part of the mean value identity: `|a_z(s) - a_{z'}(s)| <= (C+|gamma|) Lam |e| |z - z'|`. -/
lemma thd_a_sub (hf : ThermalData γ T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s : ℝ} (hs : s ∈ Icc 0 T) (z z' : Phase) (e : Pos) :
    |fderiv ℝ (ChaosF.Proofs.flhL f) (s, φ s 0 z) (0, (0, e))
      - fderiv ℝ (ChaosF.Proofs.flhL f) (s, φ s 0 z') (0, (0, e))|
      ≤ (C + |γ|) * thdFlowK C T * ‖e‖ * ‖z - z'‖ := by
  have hsw : s ∈ paddedWindow T pad := ⟨by linarith [hs.1, hf.pad_pos], by linarith [hs.2, hf.pad_pos]⟩
  rw [thd_flh_v hf (ChaosF.Proofs.flhW_mk hsw _) e, thd_flh_v hf (ChaosF.Proofs.flhW_mk hsw _) e]
  dsimp only
  have hd : -inner ℝ (score f s (φ s 0 z)) e - -inner ℝ (score f s (φ s 0 z')) e
      = -inner ℝ (score f s (φ s 0 z) - score f s (φ s 0 z')) e := by
    rw [inner_sub_left]; ring
  rw [hd, abs_neg]
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 := thd_score_sub hf hsw (φ s 0 z) (φ s 0 z')
  have h2 := thd_flow_Lam hf hφ hs z z'
  have hE : 0 ≤ ‖e‖ := norm_nonneg _
  have h3 : ‖score f s (φ s 0 z) - score f s (φ s 0 z')‖ ≤ (C + |γ|) * (thdFlowK C T * ‖z - z'‖) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (add_nonneg hf.C_pos.le (abs_nonneg γ)))
  have h4 := mul_le_mul_of_nonneg_right h3 hE
  nlinarith [h4]

/-- The auxiliary function has the derivative `(T-u) Q + gamma Phi`. -/
lemma thd_H_hasDeriv (hf : ThermalData γ T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) (z : Phase) (e : Pos) :
    HasDerivAt (fun u : ℝ => thdHf γ T f φ z e u)
      ((T - s) * thdQ γ f s (φ s 0 z) e + γ * inner ℝ (E f s (φ s 0 z).1) e) s := by
  have hg := thd_g_hasDeriv hf hφ hs z e
  have hΦ := thd_Phi_hasDeriv hf hφ hs z e
  have ha := thd_a_hasDeriv hf hφ hs z e
  have hT : HasDerivAt (fun u : ℝ => T - u) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub T
  have hGd := hg.sub (hΦ.const_mul γ)
  have key := (hT.mul hGd).sub ha
  have hsc : score f s (φ s 0 z) = thdS (γ := γ) f s (φ s 0 z) + γ • (φ s 0 z).2 := by
    unfold thdS; abel
  have hsym : inner ℝ (φ s 0 z).2 (fderiv ℝ (E f s) (φ s 0 z).1 e)
      = inner ℝ (fderiv ℝ (E f s) (φ s 0 z).1 (φ s 0 z).2) e := by
    rw [real_inner_comm]
    exact thd_DE_symm hf hs (φ s 0 z).1 e (φ s 0 z).2
  have hS : inner ℝ (score f s (φ s 0 z)) (fderiv ℝ (E f s) (φ s 0 z).1 e)
      = inner ℝ (thdS (γ := γ) f s (φ s 0 z)) (fderiv ℝ (E f s) (φ s 0 z).1 e)
        + γ * inner ℝ (fderiv ℝ (E f s) (φ s 0 z).1 (φ s 0 z).2) e := by
    rw [hsc, inner_add_left, real_inner_smul_left, hsym]
  unfold thdHf
  convert key using 1
  rw [hS]
  unfold thdQ
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Lipschitz bound of `g_z(0)`** in the phase variable (thermal data, reference flow). -/
theorem thd_g0_lip (hf : ThermalData γ T pad C c f) {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    (z z' : Phase) (e : Pos) :
    ‖fderiv ℝ (ChaosF.Proofs.flhL f) (0, z) (0, (e, 0))
      - fderiv ℝ (ChaosF.Proofs.flhL f) (0, z') (0, (e, 0))‖
      ≤ thdKG γ T C c * (‖e‖ * ‖z - z'‖) := by
  have hT := hf.T_pos
  have hC := hf.C_pos.le
  have h0 : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  have hI : ∀ u ∈ Icc (0:ℝ) T, u ∈ paddedWindow T pad := fun u hu =>
    ⟨by linarith [hu.1, hf.pad_pos], by linarith [hu.2, hf.pad_pos]⟩
  obtain ⟨N, hN⟩ : ∃ x : ℝ, x = ‖e‖ * ‖z - z'‖ := ⟨_, rfl⟩
  rw [← hN]
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨LS, hLS⟩ : ∃ x : ℝ, x = (C + |γ|) * thdFlowK C T := ⟨_, rfl⟩
  obtain ⟨MH, hMH⟩ : ∃ x : ℝ, x = T * (2 * C ^ 2 * thdFlowK C T + |γ| * thdKD C c * thdFlowK C T)
      + |γ| * (C * thdFlowK C T) := ⟨_, rfl⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => thdHf γ T f φ z e u - thdHf γ T f φ z' e u)
    (f' := fun u : ℝ => ((T - u) * thdQ γ f u (φ u 0 z) e + γ * inner ℝ (E f u (φ u 0 z).1) e)
      - ((T - u) * thdQ γ f u (φ u 0 z') e + γ * inner ℝ (E f u (φ u 0 z').1) e))
    (s := Icc 0 T) (C := MH * N)
    (fun u hu => ((thd_H_hasDeriv hf hφ (hI u hu) z e).sub
      (thd_H_hasDeriv hf hφ (hI u hu) z' e)).hasDerivWithinAt)
    (fun u hu => by
      have h := thd_H'_sub hf hφ hu z z' e
      rw [Real.norm_eq_abs]
      refine h.trans (le_of_eq ?_)
      rw [hMH, hN]
      ring)
    (convex_Icc 0 T) (left_mem_Icc.2 hT.le) (right_mem_Icc.2 hT.le)
  simp only [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hmvt
  have hself := hφ.self 0 h0 z
  have hself' := hφ.self 0 h0 z'
  have hΔ0 : (thdHf γ T f φ z e 0 - thdHf γ T f φ z' e 0)
      = T * ((fderiv ℝ (ChaosF.Proofs.flhL f) (0, z) (0, (e, 0))
          - γ * inner ℝ (E f 0 z.1) e)
        - (fderiv ℝ (ChaosF.Proofs.flhL f) (0, z') (0, (e, 0)) - γ * inner ℝ (E f 0 z'.1) e))
        - (fderiv ℝ (ChaosF.Proofs.flhL f) (0, z) (0, (0, e))
          - fderiv ℝ (ChaosF.Proofs.flhL f) (0, z') (0, (0, e))) := by
    unfold thdHf
    rw [hself, hself']
    ring
  have hΔT : (thdHf γ T f φ z e T - thdHf γ T f φ z' e T)
      = -(fderiv ℝ (ChaosF.Proofs.flhL f) (T, φ T 0 z) (0, (0, e))
          - fderiv ℝ (ChaosF.Proofs.flhL f) (T, φ T 0 z') (0, (0, e))) := by
    unfold thdHf
    ring
  have hA_T : |fderiv ℝ (ChaosF.Proofs.flhL f) (T, φ T 0 z) (0, (0, e))
      - fderiv ℝ (ChaosF.Proofs.flhL f) (T, φ T 0 z') (0, (0, e))| ≤ LS * N := by
    refine (thd_a_sub hf hφ (right_mem_Icc.2 hT.le) z z' e).trans (le_of_eq ?_)
    rw [hLS, hN]
    ring
  have hA_0 : |fderiv ℝ (ChaosF.Proofs.flhL f) (0, z) (0, (0, e))
      - fderiv ℝ (ChaosF.Proofs.flhL f) (0, z') (0, (0, e))| ≤ LS * N := by
    have h := thd_a_sub hf hφ (left_mem_Icc.2 hT.le) z z' e
    rw [hself, hself'] at h
    refine h.trans (le_of_eq ?_)
    rw [hLS, hN]
    ring
  obtain ⟨Gd, hGd⟩ : ∃ x : ℝ, x = (fderiv ℝ (ChaosF.Proofs.flhL f) (0, z) (0, (e, 0))
          - γ * inner ℝ (E f 0 z.1) e)
        - (fderiv ℝ (ChaosF.Proofs.flhL f) (0, z') (0, (e, 0)) - γ * inner ℝ (E f 0 z'.1) e) := ⟨_, rfl⟩
  rw [← hGd] at hΔ0
  -- `|Delta(0)| <= LS N + MH N T` from the mean value inequality and `|a_T| <= LS N`
  have hΔ0bd : |thdHf γ T f φ z e 0 - thdHf γ T f φ z' e 0| ≤ LS * N + MH * N * T := by
    have h1 := abs_le.1 hmvt
    have h2 := abs_le.1 hA_T
    apply abs_le.2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hΔT]
  have hTG : |T * Gd| ≤ 2 * LS * N + MH * N * T := by
    have hx : T * Gd = (thdHf γ T f φ z e 0 - thdHf γ T f φ z' e 0)
        + (fderiv ℝ (ChaosF.Proofs.flhL f) (0, z) (0, (0, e))
          - fderiv ℝ (ChaosF.Proofs.flhL f) (0, z') (0, (0, e))) := by
      linarith [hΔ0]
    rw [hx]
    have := abs_add_le (thdHf γ T f φ z e 0 - thdHf γ T f φ z' e 0)
      (fderiv ℝ (ChaosF.Proofs.flhL f) (0, z) (0, (0, e))
          - fderiv ℝ (ChaosF.Proofs.flhL f) (0, z') (0, (0, e)))
    linarith [this, hΔ0bd, hA_0]
  rw [abs_mul, abs_of_pos hT] at hTG
  have hGdN : |Gd| ≤ (2 * LS + T * MH) / T * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hT]
    nlinarith [hTG]
  -- the field part at time zero
  have hPhi : |inner ℝ (E f 0 z.1) e - inner ℝ (E f 0 z'.1) e| ≤ C * N := by
    rw [← inner_sub_left, hN]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hfl := thd_fl_hEL (FlowData.of_thermal hf) 0 h0 z.1 z'.1
    have hz : ‖z.1 - z'.1‖ ≤ ‖z - z'‖ := by rw [← Prod.fst_sub]; exact norm_fst_le _
    have h3 : ‖E f 0 z.1 - E f 0 z'.1‖ ≤ C * ‖z - z'‖ := hfl.trans (mul_le_mul_of_nonneg_left hz hC)
    have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg e)
    nlinarith [h4]
  have hsplitg : fderiv ℝ (ChaosF.Proofs.flhL f) (0, z) (0, (e, 0))
      - fderiv ℝ (ChaosF.Proofs.flhL f) (0, z') (0, (e, 0))
      = Gd + γ * (inner ℝ (E f 0 z.1) e - inner ℝ (E f 0 z'.1) e) := by
    rw [hGd]; ring
  have hKeq : thdKG γ T C c * N = (2 * LS + T * MH) / T * N + |γ| * (C * N) := by
    rw [thdKG, hLS, hMH]; ring
  rw [hsplitg]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Real.norm_eq_abs]
  have hm := mul_le_mul_of_nonneg_left hPhi (abs_nonneg γ)
  linarith [hGdN, hm, hKeq]

end ChaosF.Thd
