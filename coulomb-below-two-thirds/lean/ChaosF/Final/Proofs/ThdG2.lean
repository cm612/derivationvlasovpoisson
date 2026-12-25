module

public import ChaosF.Final.Proofs.ThdG1
public import ChaosF.Final.Proofs.ThdB

/-! # Part G, step 2: the log-Lipschitz bound in the position for thermal data (`thd_logLipX'`)

Route (TeX L11744-11758).  `u_t = thdU = log f_t + gamma (|v|^2/2 + U_t)` is `C`-Lipschitz in `v`
(`thd_vel_lip`, from the thermal score bound), `U_t` is `C`-Lipschitz in `x` (`thd_pot_lip`, from `thd_pot_grad`).
Along the reference characteristics `d/dr u_r = gamma dtPot_r` (`thd_char_u`), and `dtPot` is `K2`-Lipschitz in `x`
(explicit hypothesis `hD`, a Part F fact, not yet proved).  For `x, x'` and `v` the position-matching point
`w` of `thd_solve` gives `|w - v| <= 2/delta |x - x'|`, and the two comparisons give the bound.
Constants: `thdLipC gamma C K2 delta`, with `delta` from `thd_step_exists` (depends on `pad, C` only).
-/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology

/-- The `v`-Lipschitz bound of `u_t` in the velocity at a fixed position: `grad_v u = -(score - gamma v)`. -/
theorem thd_vel_lip {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {r : ℝ}
    (hr : r ∈ paddedWindow T pad) (p q : Phase) (hpq : p.1 = q.1) :
    ‖thdU γ f r p - thdU γ f r q‖ ≤ C * ‖p.2 - q.2‖ := by
  obtain ⟨y, a⟩ := p
  obtain ⟨y', b⟩ := q
  dsimp only at hpq
  subst hpq
  have hH : ∀ c : Pos, DifferentiableAt ℝ (fun c' : Pos => thdH γ f r (y, c')) c := fun c =>
    ((thd_H_smooth hf hr).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) c
  have hU : (fun c' : Pos => thdU γ f r (y, c')) =
      fun c' => -(thdH γ f r (y, c')) + γ * pot f r y := by
    funext c'
    unfold thdU thdH
    ring
  have hdiffU : ∀ c : Pos, DifferentiableAt ℝ (fun c' : Pos => thdU γ f r (y, c')) c := by
    intro c
    rw [hU]
    exact ((hH c).neg).add_const _
  have hgrad : ∀ c : Pos, ‖fderiv ℝ (fun c' : Pos => thdU γ f r (y, c')) c‖ ≤ C := by
    intro c
    have hHg : fderiv ℝ (fun c' : Pos => thdH γ f r (y, c')) c =
        (InnerProductSpace.toDual ℝ Pos) (gradient (fun c' : Pos => thdH γ f r (y, c')) c) :=
      (hasGradientAt_iff_hasFDerivAt.mp (hH c).hasGradientAt).fderiv
    have hgH : gradient (fun c' : Pos => thdH γ f r (y, c')) c = score f r (y, c) - γ • c :=
      (thd_H_grad hf hr (y, c)).symm
    have hfd : fderiv ℝ (fun c' : Pos => thdU γ f r (y, c')) c =
        -(fderiv ℝ (fun c' : Pos => thdH γ f r (y, c')) c) := by
      rw [hU]
      exact (((hH c).hasFDerivAt).neg.add_const (γ * pot f r y)).fderiv
    rw [hfd, norm_neg, hHg, LinearIsometryEquiv.norm_map, hgH]
    have h := hf.thermal_score_derivatives r hr (y, c) 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun c' : Pos => thdU γ f r (y, c'))
    (s := univ) (fun c _ => hdiffU c) (fun c _ => hgrad c) convex_univ (mem_univ b) (mem_univ a)
  exact key

/-- The `x`-Lipschitz bound of `U_t` (from `grad U = -E` and the bound on `E`). -/
theorem thd_pot_lip {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (x x' : Pos) :
    ‖pot f s x - pot f s x'‖ ≤ C * ‖x - x'‖ := by
  have hd : ∀ y : Pos, DifferentiableAt ℝ (pot f s) y := fun y =>
    (hasGradientAt_iff_hasFDerivAt.mp (thd_pot_grad hf hs y)).differentiableAt
  have hb : ∀ y : Pos, ‖fderiv ℝ (pot f s) y‖ ≤ C := by
    intro y
    rw [(hasGradientAt_iff_hasFDerivAt.mp (thd_pot_grad hf hs y)).fderiv, LinearIsometryEquiv.norm_map,
      norm_neg]
    have h := hf.field_derivatives s hs (y, 0) 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := pot f s) (s := univ)
    (fun y _ => hd y) (fun y _ => hb y) convex_univ (mem_univ x') (mem_univ x)

/-- The constant of `thd_logLipX'`. -/
noncomputable def thdLipC (γ C K2 δ : ℝ) : ℝ :=
  (C * Real.exp ((1 + C) * δ) + |γ| * K2 * Real.exp ((1 + C) * δ) * δ) * (1 + 2 / δ) + 2 * C / δ + |γ| * C

theorem thdLipC_pos {γ C K2 δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hK2 : 0 ≤ K2) : 0 < thdLipC γ C K2 δ := by
  unfold thdLipC
  have hE := Real.exp_pos ((1 + C) * δ)
  have h1 : 0 ≤ C * Real.exp ((1 + C) * δ) + |γ| * K2 * Real.exp ((1 + C) * δ) * δ :=
    add_nonneg (mul_nonneg hC.le hE.le)
      (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg γ) hK2) hE.le) hδ.le)
  have h2 : 0 ≤ 1 + 2 / δ := by
    have := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ.le
    linarith
  have h3 : 0 < 2 * C / δ := div_pos (by linarith) hδ
  have h4 : 0 ≤ |γ| * C := mul_nonneg (abs_nonneg γ) hC.le
  linarith [mul_nonneg h1 h2]

/-- **The comparison** for a fixed datum with a reference flow: the log-density is `thdLipC`-Lipschitz in `x`. -/
theorem thd_logLip_core {γ T pad C c K2 : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) (hK2 : 0 ≤ K2)
    (hEL : ∀ r ∈ paddedWindow T pad, ∀ a b : Pos, ‖E f r a - E f r b‖ ≤ C * ‖a - b‖)
    (hD : ∀ r ∈ paddedWindow T pad, ∀ x x' : Pos, |dtPot f r x - dtPot f r x'| ≤ K2 * ‖x - x'‖)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hδp : δ ≤ pad / 2)
    (hδK : C * Real.exp ((1 + C) * δ) * δ ≤ 1 / 4)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x x' v : Pos) :
    |Real.log (f t (x, v)) - Real.log (f t (x', v))| ≤ thdLipC γ C K2 δ * ‖x - x'‖ := by
  have hpad := hf.pad_pos
  have hC : 0 ≤ C := hf.C_pos.le
  have hE1 : 0 < Real.exp ((1 + C) * δ) := Real.exp_pos _
  have hpadW : ∀ u : ℝ, -pad < u → u < T + pad → u ∈ paddedWindow T pad := fun u h1 h2 => by
    simp only [paddedWindow, Set.mem_Ioo]
    exact ⟨h1, h2⟩
  obtain ⟨ht0, htT⟩ := ht
  have ht' : t ∈ paddedWindow T pad := hpadW t (by linarith) (by linarith)
  have hs' : t + δ ∈ paddedWindow T pad := hpadW (t + δ) (by linarith) (by linarith)
  have hcov : Icc t (t + δ) ⊆ paddedWindow T pad := fun u hu =>
    hpadW u (by linarith [hu.1]) (by linarith [hu.2])
  obtain ⟨w, hw⟩ := thd_solve hf.C_pos.le hEL hφ ht' hδ0 hcov hδK x x' v
  -- the matched velocity
  have hsub := thd_phase_sub_norm x v x' w
  have hK0 : 0 ≤ C * Real.exp ((1 + C) * δ) * δ ^ 2 :=
    mul_nonneg (mul_nonneg hC hE1.le) (sq_nonneg δ)
  have hKδ : C * Real.exp ((1 + C) * δ) * δ ^ 2 ≤ δ / 4 := by
    have e : C * Real.exp ((1 + C) * δ) * δ ^ 2 = (C * Real.exp ((1 + C) * δ) * δ) * δ := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hδK hδ0.le
    linarith
  have hgap := thd_gap hC hEL hφ ht' hδ0 hcov (x, v) (x', w)
  have hR : ‖(x - x') + δ • (v - w)‖ ≤ C * Real.exp ((1 + C) * δ) * δ ^ 2 * (‖x - x'‖ + ‖v - w‖) := by
    have h1 : ‖(x - x') + δ • (v - w)‖ =
        ‖((φ (t + δ) t (x, v)).1 - (x, v).1 - δ • (x, v).2) -
          ((φ (t + δ) t (x', w)).1 - (x', w).1 - δ • (x', w).2)‖ := by
      rw [← norm_neg]
      congr 1
      dsimp only
      rw [hw]
      simp only [smul_sub]
      abel
    rw [h1]
    exact hgap.trans (mul_le_mul_of_nonneg_left hsub hK0)
  -- the velocity difference is small compared with the position difference
  have hδa : δ * ‖x - x'‖ ≤ ‖x - x'‖ := mul_le_of_le_one_left (norm_nonneg _) hδ1
  have htri : δ * ‖v - w‖ ≤ ‖x - x'‖ + (δ / 4) * (‖x - x'‖ + ‖v - w‖) := by
    have e1 : ‖δ • (v - w)‖ = δ * ‖v - w‖ := by rw [norm_smul, Real.norm_of_nonneg hδ0.le]
    have tri : ‖δ • (v - w)‖ ≤ ‖(x - x') + δ • (v - w)‖ + ‖x - x'‖ := by
      have := norm_sub_le ((x - x') + δ • (v - w)) (x - x')
      rwa [show (x - x') + δ • (v - w) - (x - x') = δ • (v - w) by abel] at this
    have h5 := mul_le_mul_of_nonneg_right hKδ (add_nonneg (norm_nonneg (x - x')) (norm_nonneg (v - w)))
    linarith
  have hb1 : δ * ‖v - w‖ ≤ 2 * ‖x - x'‖ := by
    have e3 : δ / 4 * (‖x - x'‖ + ‖v - w‖) = δ / 4 * ‖x - x'‖ + δ / 4 * ‖v - w‖ := by ring
    linarith [norm_nonneg (x - x'), norm_nonneg (v - w)]
  have hb2 : ‖v - w‖ ≤ 2 / δ * ‖x - x'‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ0]
    linarith
  -- the velocities at time `t + δ` (flow Lipschitz)
  have hs'' := hs'
  have hvel : ‖(φ (t + δ) t (x, v)).2 - (φ (t + δ) t (x', w)).2‖ ≤
      Real.exp ((1 + C) * δ) * (‖x - x'‖ + ‖v - w‖) := by
    have hfl := thd_flow_lip hC hEL hφ ht' hcov hδ0.le (x, v) (x', w) δ ⟨hδ0.le, le_rfl⟩
    exact (thd_snd_sub_le _ _).trans (hfl.trans (mul_le_mul_of_nonneg_left hsub hE1.le))
  have hvel1 : ‖thdU γ f (t + δ) (φ (t + δ) t (x, v)) - thdU γ f (t + δ) (φ (t + δ) t (x', w))‖ ≤
      C * (Real.exp ((1 + C) * δ) * (‖x - x'‖ + ‖v - w‖)) := by
    refine (thd_vel_lip hf hs'' _ _ hw.symm).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact hvel
  -- the position difference along the characteristics, with `|h(r+) - h(r)|` controlled by `dtPot`
  have hXX : ∀ r ∈ Icc t (t + δ), ‖(φ r t (x, v)).1 - (φ r t (x', w)).1‖ ≤
      Real.exp ((1 + C) * δ) * (‖x - x'‖ + ‖v - w‖) := by
    intro r hr
    have hfl := thd_flow_lip hC hEL hφ ht' hcov hδ0.le (x, v) (x', w) (r - t)
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have e : t + (r - t) = r := by ring
    rw [e] at hfl
    have hfst : ‖(φ r t (x, v)).1 - (φ r t (x', w)).1‖ ≤ ‖φ r t (x, v) - φ r t (x', w)‖ := by
      rw [← Prod.fst_sub]; exact norm_fst_le _
    have hexp : Real.exp ((1 + C) * (r - t)) ≤ Real.exp ((1 + C) * δ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by linarith))
    exact (hfst.trans hfl).trans (mul_le_mul hexp hsub (norm_nonneg _) hE1.le)
  have hbd : ∀ r ∈ Icc t (t + δ), ‖γ * dtPot f r (φ r t (x, v)).1 - γ * dtPot f r (φ r t (x', w)).1‖ ≤
      |γ| * (K2 * (Real.exp ((1 + C) * δ) * (‖x - x'‖ + ‖v - w‖))) := by
    intro r hr
    have hd := hD r (hcov hr) (φ r t (x, v)).1 (φ r t (x', w)).1
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left (hXX r hr) hK2)) (abs_nonneg γ)
  have hder : ∀ r ∈ Icc t (t + δ), HasDerivWithinAt
      (fun r' => thdU γ f r' (φ r' t (x, v)) - thdU γ f r' (φ r' t (x', w)))
      (γ * dtPot f r (φ r t (x, v)).1 - γ * dtPot f r (φ r t (x', w)).1) (Icc t (t + δ)) r := by
    intro r hr
    have hrW : r ∈ paddedWindow T pad := hcov hr
    exact ((thd_char_u hf hφ ht' hrW (x, v)).sub (thd_char_u hf hφ ht' hrW (x', w))).hasDerivWithinAt
  have hG := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Icc t (t + δ))
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  have e0 : t + δ - t = δ := by ring
  simp only [hφ.self t ht' (x, v), hφ.self t ht' (x', w)] at hG
  rw [e0, Real.norm_of_nonneg hδ0.le] at hG
  -- the bound on `u_t(x,v) - u_t(x',w)`
  have hT : ‖thdU γ f t (x, v) - thdU γ f t (x', w)‖ ≤
      (C * Real.exp ((1 + C) * δ) + |γ| * K2 * Real.exp ((1 + C) * δ) * δ) * (‖x - x'‖ + ‖v - w‖) := by
    have hT1 := norm_sub_le (thdU γ f (t + δ) (φ (t + δ) t (x, v)) - thdU γ f (t + δ) (φ (t + δ) t (x', w)))
      ((thdU γ f (t + δ) (φ (t + δ) t (x, v)) - thdU γ f (t + δ) (φ (t + δ) t (x', w))) -
        (thdU γ f t (x, v) - thdU γ f t (x', w)))
    rw [sub_sub_cancel] at hT1
    have e2 : (C * Real.exp ((1 + C) * δ) + |γ| * K2 * Real.exp ((1 + C) * δ) * δ) * (‖x - x'‖ + ‖v - w‖) =
        C * (Real.exp ((1 + C) * δ) * (‖x - x'‖ + ‖v - w‖)) +
          |γ| * (K2 * (Real.exp ((1 + C) * δ) * (‖x - x'‖ + ‖v - w‖))) * δ := by ring
    rw [e2]
    have hm := mul_le_mul_of_nonneg_right hG hδ0.le
    linarith
  -- the potential term and the conversion `log f = u - gamma (|v|^2/2 + U)`
  have hlogU : ∀ (y : Pos) (a : Pos), Real.log (f t (y, a)) =
      thdU γ f t (y, a) - γ * (‖a‖ ^ 2 / 2 + pot f t y) := by
    intro y a
    unfold thdU
    ring
  have hpot := thd_pot_lip hf ht' x x'
  have hwv : ‖thdU γ f t (x', w) - thdU γ f t (x', v)‖ ≤ C * ‖v - w‖ := by
    have := thd_vel_lip hf ht' (x', w) (x', v) rfl
    rw [norm_sub_rev v w]
    exact this
  have hKq : 0 ≤ C * Real.exp ((1 + C) * δ) + |γ| * K2 * Real.exp ((1 + C) * δ) * δ :=
    add_nonneg (mul_nonneg hC hE1.le) (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg γ) hK2) hE1.le) hδ0.le)
  have hA := mul_le_mul_of_nonneg_left hb2 hKq
  have hsplit : thdU γ f t (x, v) - thdU γ f t (x', v) =
      (thdU γ f t (x, v) - thdU γ f t (x', w)) + (thdU γ f t (x', w) - thdU γ f t (x', v)) := by ring
  have hlog : Real.log (f t (x, v)) - Real.log (f t (x', v)) =
      (thdU γ f t (x, v) - thdU γ f t (x', v)) - γ * (pot f t x - pot f t x') := by
    rw [hlogU x v, hlogU x' v]
    ring
  have hfinal : |Real.log (f t (x, v)) - Real.log (f t (x', v))| ≤
      ‖thdU γ f t (x, v) - thdU γ f t (x', v)‖ + |γ| * ‖pot f t x - pot f t x'‖ := by
    rw [hlog, Real.norm_eq_abs]
    have h1 := norm_sub_le (thdU γ f t (x, v) - thdU γ f t (x', v)) (γ * (pot f t x - pot f t x'))
    rw [norm_mul, Real.norm_eq_abs] at h1
    rw [Real.norm_eq_abs] at h1
    exact h1
  have hsum : ‖thdU γ f t (x, v) - thdU γ f t (x', v)‖ ≤
      (C * Real.exp ((1 + C) * δ) + |γ| * K2 * Real.exp ((1 + C) * δ) * δ) * (‖x - x'‖ + ‖v - w‖) +
        C * ‖v - w‖ := by
    rw [hsplit]
    have := norm_add_le (thdU γ f t (x, v) - thdU γ f t (x', w)) (thdU γ f t (x', w) - thdU γ f t (x', v))
    linarith
  have hpotm : |γ| * ‖pot f t x - pot f t x'‖ ≤ |γ| * (C * ‖x - x'‖) :=
    mul_le_mul_of_nonneg_left hpot (abs_nonneg γ)
  have hsplit2 : (C * Real.exp ((1 + C) * δ) + |γ| * K2 * Real.exp ((1 + C) * δ) * δ) * (‖x - x'‖ + ‖v - w‖) =
      (C * Real.exp ((1 + C) * δ) + |γ| * K2 * Real.exp ((1 + C) * δ) * δ) * ‖x - x'‖ +
        (C * Real.exp ((1 + C) * δ) + |γ| * K2 * Real.exp ((1 + C) * δ) * δ) * ‖v - w‖ := by ring
  have hgoalC : thdLipC γ C K2 δ * ‖x - x'‖ =
      (C * Real.exp ((1 + C) * δ) + |γ| * K2 * Real.exp ((1 + C) * δ) * δ) * ‖x - x'‖ +
        (C * Real.exp ((1 + C) * δ) + |γ| * K2 * Real.exp ((1 + C) * δ) * δ) * (2 / δ * ‖x - x'‖) +
        2 * C / δ * ‖x - x'‖ + |γ| * C * ‖x - x'‖ := by
    unfold thdLipC
    ring
  have hA' : (C * Real.exp ((1 + C) * δ) + |γ| * K2 * Real.exp ((1 + C) * δ) * δ) * ‖v - w‖ ≤
      (C * Real.exp ((1 + C) * δ) + |γ| * K2 * Real.exp ((1 + C) * δ) * δ) * (2 / δ * ‖x - x'‖) := hA
  have hC2 : C * ‖v - w‖ ≤ C * (2 / δ * ‖x - x'‖) := mul_le_mul_of_nonneg_left hb2 hC
  have hC3 : 2 * C / δ * ‖x - x'‖ = C * (2 / δ * ‖x - x'‖) := by ring
  have hpotm' : |γ| * (C * ‖x - x'‖) = |γ| * C * ‖x - x'‖ := by ring
  rw [hgoalC]
  linarith [hfinal, hsum, hT, hpotm, hsplit2, hA', hC2, hC3, hpotm', hpotm]

/-- **`thd_logLipX'`**: the log-density of thermal data is `C1`-Lipschitz in the position, uniformly in `v` and
`t` in `[0,T]`.  Hypotheses (Part F facts, not yet proved): the reference flow exists, the field is `C`-Lipschitz in
`x` (from the density bounds), and `dtPot` is `K2`-Lipschitz in `x` (from `d_x d_t U = int d_x d_t rho / |.|`). -/
theorem thd_logLipX' (γ T pad C c K2 : ℝ) (hK2 : 0 ≤ K2)
    (hflow : ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f → ∃ φ, ReferenceFlow T pad f φ)
    (hEL : ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f →
      ∀ r ∈ paddedWindow T pad, ∀ a b : Pos, ‖E f r a - E f r b‖ ≤ C * ‖a - b‖)
    (hD : ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f →
      ∀ r ∈ paddedWindow T pad, ∀ x x' : Pos, |dtPot f r x - dtPot f r x'| ≤ K2 * ‖x - x'‖) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f → LogLipX T C1 f := by
  by_cases h : 0 < pad ∧ 0 < C
  · obtain ⟨δ, hδ0, hδp, hδ1, hδK⟩ := thd_step_exists pad C h.1 h.2
    refine ⟨thdLipC γ C K2 δ, thdLipC_pos h.2 hδ0 hK2, fun f hf t ht x x' v => ?_⟩
    obtain ⟨φ, hφ⟩ := hflow f hf
    exact thd_logLip_core hf hφ hK2 (hEL f hf) (hD f hf) hδ0 hδ1 hδp hδK ht x x' v
  · exact ⟨1, one_pos, fun f hf => (h ⟨hf.pad_pos, hf.C_pos⟩).elim⟩

end ChaosF.Thd
