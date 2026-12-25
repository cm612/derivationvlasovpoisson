module

public import ChaosF.Final.Proofs.ThdA

/-! # Part G, step 1: flow estimates for the thermal reference flow

Given a reference flow `phi` (`ReferenceFlow T pad f phi`) whose field `E f r` is `C`-Lipschitz in the position
(hypothesis `hEL`, a consequence of the density bounds), the phase flow is `exp((1+C)u)`-Lipschitz (`thd_flow_lip`),
the position deviation after time `delta` corrected by the free motion is `O(delta^2)` (`thd_gap`), and a short
time `delta` allows to match the positions of two phase points at time `t+delta` (`thd_solve`).
These are the thermal copies of `ll_gap`, `ll_solve` of `ChaosF.Proofs` (`Section6/Proofs/LogLip.lean`). -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology

/-- The lag-path `u |-> phi (t+u) t z` is continuous on the window. -/
theorem thd_lag_cont {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t b : ℝ} (ht : t ∈ paddedWindow T pad)
    (hW : ∀ x ∈ Icc (0 : ℝ) b, t + x ∈ paddedWindow T pad) (z : Phase) :
    ContinuousOn (fun x => φ (t + x) t z) (Icc 0 b) := by
  intro x hx
  have hd := hφ.deriv t ht (t + x) (hW x hx) z
  have hc : ContinuousAt (fun u => φ u t z) (t + x) := hd.continuousAt
  have hl : ContinuousAt (fun y : ℝ => t + y) x := (continuous_const.add continuous_id).continuousAt
  exact (hc.comp hl).continuousWithinAt

/-- **Flow Lipschitz bound** (copy of `RepulsiveChaos.shell_flow_lip`, field Lipschitz as a hypothesis). -/
theorem thd_flow_lip {T pad C : ℝ} {f : ℝ → Phase → ℝ} (hC : 0 ≤ C)
    (hEL : ∀ r ∈ paddedWindow T pad, ∀ a b : Pos, ‖E f r a - E f r b‖ ≤ C * ‖a - b‖)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t b : ℝ}
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + b) ⊆ paddedWindow T pad) (hb : 0 ≤ b)
    (z1 z2 : Phase) :
    ∀ u ∈ Icc 0 b, ‖φ (t + u) t z1 - φ (t + u) t z2‖ ≤ Real.exp ((1 + C) * u) * ‖z1 - z2‖ := by
  have hW : ∀ x ∈ Icc 0 b, t + x ∈ paddedWindow T pad := fun x hx =>
    hcov ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let g : ℝ → Phase := fun x => φ (t + x) t z1 - φ (t + x) t z2
  have hcont : ContinuousOn g (Icc 0 b) :=
    (thd_lag_cont hφ ht hW z1).sub (thd_lag_cont hφ ht hW z2)
  have hderiv : ∀ x ∈ Ico 0 b, HasDerivWithinAt g
      ((φ (t + x) t z1).2 - (φ (t + x) t z2).2,
        E f (t + x) (φ (t + x) t z1).1 - E f (t + x) (φ (t + x) t z2).1) (Ici x) x := by
    intro x hx
    have hs : t + x ∈ paddedWindow T pad := hW x (Ico_subset_Icc_self hx)
    have e1 := (hφ.deriv t ht (t + x) hs z1).comp_const_add t x
    have e2 := (hφ.deriv t ht (t + x) hs z2).comp_const_add t x
    exact ((e1.sub e2)).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico 0 b,
      ‖((φ (t + x) t z1).2 - (φ (t + x) t z2).2,
        E f (t + x) (φ (t + x) t z1).1 - E f (t + x) (φ (t + x) t z2).1)‖ ≤
        (1 + C) * ‖g x‖ + 0 := by
    intro x hx
    have hs : t + x ∈ paddedWindow T pad := hW x (Ico_subset_Icc_self hx)
    have hlip := hEL (t + x) hs (φ (t + x) t z1).1 (φ (t + x) t z2).1
    have hgx : ‖g x‖ = ‖φ (t + x) t z1 - φ (t + x) t z2‖ := rfl
    have hfst : ‖(φ (t + x) t z1).1 - (φ (t + x) t z2).1‖ ≤ ‖g x‖ := by
      rw [hgx, ← Prod.fst_sub]; exact norm_fst_le _
    have hsnd : ‖(φ (t + x) t z1).2 - (φ (t + x) t z2).2‖ ≤ ‖g x‖ := by
      rw [hgx, ← Prod.snd_sub]; exact norm_snd_le _
    have hg0 : 0 ≤ ‖g x‖ := norm_nonneg _
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have := hsnd
      nlinarith
    · have h2 := mul_le_mul_of_nonneg_left hfst hC
      have h3 : C * ‖g x‖ ≤ (1 + C) * ‖g x‖ := by nlinarith
      rw [add_zero]
      linarith
  have hg0 : ‖g 0‖ ≤ ‖z1 - z2‖ := by
    simp [g, hφ.self t ht z1, hφ.self t ht z2]
  have hK : (1 + C) ≠ 0 := by linarith
  intro u hu
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := g)
    (f' := fun x => ((φ (t + x) t z1).2 - (φ (t + x) t z2).2,
      E f (t + x) (φ (t + x) t z1).1 - E f (t + x) (φ (t + x) t z2).1))
    (δ := ‖z1 - z2‖) (K := 1 + C) (ε := 0) hcont hderiv hg0
    (fun x hx => by simpa using hbound x hx) u hu
  rw [gronwallBound_of_K_ne_0 hK] at key
  have : g u = φ (t + u) t z1 - φ (t + u) t z2 := rfl
  rw [← this]
  simpa [mul_comm] using key

theorem thd_snd_hasDeriv {g : ℝ → Phase} {D : Phase} {u : ℝ} (h : HasDerivAt g D u) :
    HasDerivAt (fun x => (g x).2) D.2 u :=
  (show HasFDerivAt (Prod.snd : Pos × Pos → Pos) (ContinuousLinearMap.snd ℝ Pos Pos) (g u) from
    hasFDerivAt_snd).comp_hasDerivAt u h

theorem thd_fst_hasDeriv {g : ℝ → Phase} {D : Phase} {u : ℝ} (h : HasDerivAt g D u) :
    HasDerivAt (fun x => (g x).1) D.1 u :=
  (show HasFDerivAt (Prod.fst : Pos × Pos → Pos) (ContinuousLinearMap.fst ℝ Pos Pos) (g u) from
    hasFDerivAt_fst).comp_hasDerivAt u h

theorem thd_path_deriv {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) {u : ℝ}
    (hu : t + u ∈ paddedWindow T pad) (z : Phase) :
    HasDerivAt (fun x => φ (t + x) t z)
      ((φ (t + u) t z).2, E f (t + u) (φ (t + u) t z).1) u :=
  (hφ.deriv t ht (t + u) hu z).comp_const_add t u

theorem thd_norm_prod_le (a b : Pos) : ‖((a, b) : Phase)‖ ≤ ‖a‖ + ‖b‖ := by
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg b)) (le_add_of_nonneg_left (norm_nonneg a))

theorem thd_phase_sub_norm (a b c d : Pos) : ‖((a, b) : Phase) - ((c, d) : Phase)‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  rw [Prod.mk_sub_mk]
  exact thd_norm_prod_le _ _

theorem thd_snd_sub_le (a b : Phase) : ‖a.2 - b.2‖ ≤ ‖a - b‖ := by
  rw [← Prod.snd_sub]
  exact norm_snd_le _

/-- **Displacement of the flow**: the position deviation after time `delta`, corrected by the free motion, is
`O(delta^2)` in the initial phase difference (copy of `ll_gap`). -/
theorem thd_gap {T pad C : ℝ} {f : ℝ → Phase → ℝ} (hC : 0 ≤ C)
    (hEL : ∀ r ∈ paddedWindow T pad, ∀ a b : Pos, ‖E f r a - E f r b‖ ≤ C * ‖a - b‖)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t δ : ℝ}
    (ht : t ∈ paddedWindow T pad) (hδ : 0 < δ) (hcov : Icc t (t + δ) ⊆ paddedWindow T pad)
    (z1 z2 : Phase) :
    ‖((φ (t + δ) t z1).1 - z1.1 - δ • z1.2) - ((φ (t + δ) t z2).1 - z2.1 - δ • z2.2)‖ ≤
      C * Real.exp ((1 + C) * δ) * δ ^ 2 * ‖z1 - z2‖ := by
  have hK0 : 0 ≤ C * Real.exp ((1 + C) * δ) * ‖z1 - z2‖ :=
    mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (norm_nonneg _)
  have hW : ∀ u ∈ Icc (0 : ℝ) δ, t + u ∈ paddedWindow T pad := fun u hu =>
    hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hbound1 : ∀ u ∈ Icc (0 : ℝ) δ,
      ‖E f (t + u) (φ (t + u) t z1).1 - E f (t + u) (φ (t + u) t z2).1‖ ≤
        C * Real.exp ((1 + C) * δ) * ‖z1 - z2‖ := by
    intro u hu
    have h1 := hEL (t + u) (hW u hu) (φ (t + u) t z1).1 (φ (t + u) t z2).1
    have h2 := thd_flow_lip hC hEL hφ ht hcov hδ.le z1 z2 u hu
    have h3 : ‖(φ (t + u) t z1).1 - (φ (t + u) t z2).1‖ ≤ ‖φ (t + u) t z1 - φ (t + u) t z2‖ := by
      rw [← Prod.fst_sub]; exact norm_fst_le _
    have h4 : Real.exp ((1 + C) * u) ≤ Real.exp ((1 + C) * δ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (by linarith))
    calc ‖E f (t + u) (φ (t + u) t z1).1 - E f (t + u) (φ (t + u) t z2).1‖
        ≤ C * ‖(φ (t + u) t z1).1 - (φ (t + u) t z2).1‖ := h1
      _ ≤ C * (Real.exp ((1 + C) * u) * ‖z1 - z2‖) := mul_le_mul_of_nonneg_left (h3.trans h2) hC
      _ ≤ C * (Real.exp ((1 + C) * δ) * ‖z1 - z2‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)) hC
      _ = C * Real.exp ((1 + C) * δ) * ‖z1 - z2‖ := by ring
  set h : ℝ → Pos := fun u => (φ (t + u) t z1).2 - (φ (t + u) t z2).2 - (z1.2 - z2.2) with hh
  have hderivh : ∀ u ∈ Icc (0 : ℝ) δ, HasDerivWithinAt h
      (E f (t + u) (φ (t + u) t z1).1 - E f (t + u) (φ (t + u) t z2).1)
      (Icc (0 : ℝ) δ) u := by
    intro u hu
    have d1 := thd_snd_hasDeriv (thd_path_deriv hφ ht (hW u hu) z1)
    have d2 := thd_snd_hasDeriv (thd_path_deriv hφ ht (hW u hu) z2)
    exact ((d1.sub d2).sub_const _).hasDerivWithinAt
  have hh0 : h 0 = 0 := by
    simp only [hh, add_zero, hφ.self t ht z1, hφ.self t ht z2, sub_self]
  have hhb : ∀ u ∈ Icc (0 : ℝ) δ, ‖h u‖ ≤ C * Real.exp ((1 + C) * δ) * ‖z1 - z2‖ * δ := by
    intro u hu
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderivh
      (fun x hx => hbound1 x hx) (convex_Icc (0 : ℝ) δ) (left_mem_Icc.mpr hδ.le) hu
    rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1] : (0 : ℝ) ≤ u)] at key
    exact key.trans (mul_le_mul_of_nonneg_left hu.2 hK0)
  set k : ℝ → Pos := fun u => ((φ (t + u) t z1).1 - (φ (t + u) t z2).1) - (z1.1 - z2.1) - u • (z1.2 - z2.2)
    with hk
  have hderivk : ∀ u ∈ Icc (0 : ℝ) δ, HasDerivWithinAt k (h u) (Icc (0 : ℝ) δ) u := by
    intro u hu
    have d1 := thd_fst_hasDeriv (thd_path_deriv hφ ht (hW u hu) z1)
    have d2 := thd_fst_hasDeriv (thd_path_deriv hφ ht (hW u hu) z2)
    have dd : HasDerivAt (fun x : ℝ => x • (z1.2 - z2.2)) (z1.2 - z2.2) u := by
      simpa using (hasDerivAt_id' u).smul_const (z1.2 - z2.2)
    exact ((((d1.sub d2).sub_const _).sub dd)).hasDerivWithinAt
  have hk0 : k 0 = 0 := by
    simp only [hk, add_zero, hφ.self t ht z1, hφ.self t ht z2, sub_self, zero_smul]
  have hkδ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderivk
    (fun x hx => hhb x hx) (convex_Icc (0 : ℝ) δ) (left_mem_Icc.mpr hδ.le) (right_mem_Icc.mpr hδ.le)
  rw [hk0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hδ] at hkδ
  have hgoal : ((φ (t + δ) t z1).1 - z1.1 - δ • z1.2) - ((φ (t + δ) t z2).1 - z2.1 - δ • z2.2) = k δ := by
    simp only [hk, smul_sub]
    abel
  rw [hgoal]
  calc ‖k δ‖ ≤ C * Real.exp ((1 + C) * δ) * ‖z1 - z2‖ * δ * δ := hkδ
    _ = C * Real.exp ((1 + C) * δ) * δ ^ 2 * ‖z1 - z2‖ := by ring

/-- The fixed point: the position at time `t + delta` of `(x', w)` matches that of `(x, v)` (copy of `ll_solve`). -/
theorem thd_solve {T pad C : ℝ} {f : ℝ → Phase → ℝ} (hC : 0 ≤ C)
    (hEL : ∀ r ∈ paddedWindow T pad, ∀ a b : Pos, ‖E f r a - E f r b‖ ≤ C * ‖a - b‖)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t δ : ℝ}
    (ht : t ∈ paddedWindow T pad) (hδ : 0 < δ) (hcov : Icc t (t + δ) ⊆ paddedWindow T pad)
    (hK : C * Real.exp ((1 + C) * δ) * δ ≤ 1 / 4) (x x' v : Pos) :
    ∃ w : Pos, (φ (t + δ) t (x', w)).1 = (φ (t + δ) t (x, v)).1 := by
  obtain ⟨G, hG⟩ : ∃ G : Pos → Pos, ∀ w, G w = (φ (t + δ) t (x', w)).1 - x' - δ • w :=
    ⟨fun w => (φ (t + δ) t (x', w)).1 - x' - δ • w, fun w => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Pos → Pos, ∀ w, F w = δ⁻¹ • ((φ (t + δ) t (x, v)).1 - x' - G w) :=
    ⟨fun w => δ⁻¹ • ((φ (t + δ) t (x, v)).1 - x' - G w), fun w => rfl⟩
  have hgap : ∀ w1 w2 : Pos, ‖G w1 - G w2‖ ≤ C * Real.exp ((1 + C) * δ) * δ ^ 2 * ‖w1 - w2‖ := by
    intro w1 w2
    have hg := thd_gap hC hEL hφ ht hδ hcov (x', w1) (x', w2)
    have hd : ‖((x', w1) : Phase) - (x', w2)‖ ≤ ‖w1 - w2‖ := by
      have := thd_phase_sub_norm x' w1 x' w2
      rwa [sub_self, norm_zero, zero_add] at this
    rw [hG, hG]
    exact hg.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (sq_nonneg δ)))
  have hlip : ∀ w1 w2 : Pos, ‖F w1 - F w2‖ ≤ (1 / 4) * ‖w1 - w2‖ := by
    intro w1 w2
    have hFd : F w1 - F w2 = δ⁻¹ • (G w2 - G w1) := by
      rw [hF, hF, ← smul_sub]
      congr 1
      abel
    calc ‖F w1 - F w2‖ = δ⁻¹ * ‖G w1 - G w2‖ := by
          rw [hFd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), norm_sub_rev]
      _ ≤ δ⁻¹ * (C * Real.exp ((1 + C) * δ) * δ ^ 2 * ‖w1 - w2‖) :=
          mul_le_mul_of_nonneg_left (hgap w1 w2) (inv_nonneg.mpr hδ.le)
      _ = (C * Real.exp ((1 + C) * δ) * δ) * ‖w1 - w2‖ := by
          field_simp
      _ ≤ (1 / 4) * ‖w1 - w2‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have hc : ContractingWith (1 / 4 : NNReal) F := by
    unfold ContractingWith
    refine ⟨by norm_num, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro w1 w2
    rw [dist_eq_norm, dist_eq_norm]
    have h14 : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
    rw [h14]
    exact hlip w1 w2
  obtain ⟨w, hw⟩ : ∃ w, F w = w := ⟨_, hc.fixedPoint_isFixedPt⟩
  refine ⟨w, ?_⟩
  have hw' : δ⁻¹ • ((φ (t + δ) t (x, v)).1 - x' - G w) = w := by rw [← hF]; exact hw
  have h1 : δ • (δ⁻¹ • ((φ (t + δ) t (x, v)).1 - x' - G w)) = δ • w := by rw [hw']
  rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, hG] at h1
  rw [← sub_eq_zero]
  have e : (φ (t + δ) t (x', w)).1 - (φ (t + δ) t (x, v)).1 =
      -((φ (t + δ) t (x, v)).1 - x' - ((φ (t + δ) t (x', w)).1 - x' - δ • w) - δ • w) := by abel
  rw [e, h1, sub_self, neg_zero]

/-- The time step: `0 < delta <= min(1, pad/2)` with `C e^{(1+C)delta} delta <= 1/4`. -/
theorem thd_step_exists (pad C : ℝ) (hpad : 0 < pad) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ pad / 2 ∧ δ ≤ 1 ∧ C * Real.exp ((1 + C) * δ) * δ ≤ 1 / 4 := by
  have hE : 0 < Real.exp (1 + C) := Real.exp_pos _
  have hδa : 0 < 1 / (4 * C * Real.exp (1 + C)) := by positivity
  refine ⟨min (pad / 2) (min 1 (1 / (4 * C * Real.exp (1 + C)))), lt_min (by linarith)
    (lt_min one_pos hδa), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  have hδpos : 0 < min (pad / 2) (min 1 (1 / (4 * C * Real.exp (1 + C)))) :=
    lt_min (by linarith) (lt_min one_pos hδa)
  have hδ1 : min (pad / 2) (min 1 (1 / (4 * C * Real.exp (1 + C)))) ≤ 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : min (pad / 2) (min 1 (1 / (4 * C * Real.exp (1 + C)))) ≤ 1 / (4 * C * Real.exp (1 + C)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  generalize min (pad / 2) (min 1 (1 / (4 * C * Real.exp (1 + C)))) = δ at hδpos hδ1 hδ2 ⊢
  have hexp : Real.exp ((1 + C) * δ) ≤ Real.exp (1 + C) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (by linarith) hδ1)
  calc C * Real.exp ((1 + C) * δ) * δ ≤ C * Real.exp (1 + C) * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC.le) hδpos.le
    _ ≤ C * Real.exp (1 + C) * (1 / (4 * C * Real.exp (1 + C))) :=
        mul_le_mul_of_nonneg_left hδ2 (by positivity)
    _ = 1 / 4 := by field_simp

end ChaosF.Thd
