module

public import ChaosF.Final.Proofs.ThdH2
public import ChaosF.Final.Proofs.ThdG1

/-! # Part G, step H4: general flow bounds for base and thermal data (`thd_fl_*`)

For a datum with `FlowData T pad C c f` (base or thermal, constant `C`) and its reference flow `phi`
(`ReferenceFlow`, from `thd_fl_referenceFlow` in H2), the following hold on the padded window, the times lying in it.

* `thd_fl_speed`: the velocity moves at most with speed `C`: `|v(u) - v(v)| <= C |u - v|` along a path.
* `thd_fl_displacement`: `|x(u) - x(t) - (u-t) v(t)| <= C |u-t|^2` (the free motion is corrected).
* `thd_fl_phase_lip`: `phi u t` is `exp((1+C)|u-t|)`-Lipschitz on phase space, for all `u, t` in the window.
  The forward case is `thd_flow_lip` (ThdG1) with the field bound `thd_fl_hEL`; the backward case is a
  Gronwall estimate on the reversed path `x |-> phi (t - x) t` (`thd_fl_phase_lip_bwd`). -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology

variable {T pad C c : ℝ} {f : ℝ → Phase → ℝ}

/-- The velocity component of the flow has derivative `E_r(x(r))`. -/
theorem thd_fl_snd_deriv {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) {r : ℝ} (hr : r ∈ paddedWindow T pad) :
    HasDerivAt (fun u => (φ u t z).2) (E f r (φ r t z).1) r :=
  thd_snd_hasDeriv (hφ.deriv t ht r hr z)

/-- **Speed**: `|v(u) - v(v)| <= C |u - v|` along a path in the window. -/
theorem thd_fl_speed (hf : FlowData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) {u v : ℝ}
    (hW : uIcc u v ⊆ paddedWindow T pad) :
    ‖(φ u t z).2 - (φ v t z).2‖ ≤ C * ‖u - v‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => (φ r t z).2)
    (f' := fun r => E f r (φ r t z).1)
    (fun _ hr => (thd_fl_snd_deriv hφ ht z (hW hr)).hasDerivWithinAt)
    (fun _ hr => hf.field_bound _ (hW hr) _) (convex_uIcc u v) (right_mem_uIcc) (left_mem_uIcc)

/-- For `r` between `t` and `u`, `|r - t| <= |u - t|`. -/
theorem thd_fl_abs_sub_le_of_mem {t u r : ℝ} (hr : r ∈ uIcc t u) : ‖r - t‖ ≤ ‖u - t‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- **Displacement**: `|x(u) - x(t) - (u-t) v(t)| <= C |u-t|^2`. -/
theorem thd_fl_displacement (hf : FlowData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) {u : ℝ}
    (hW : uIcc t u ⊆ paddedWindow T pad) :
    ‖(φ u t z).1 - (z.1 + (u - t) • z.2)‖ ≤ C * ‖u - t‖ * ‖u - t‖ := by
  have hD : ∀ r ∈ uIcc t u, HasDerivWithinAt (fun x => (φ x t z).1 - (z.1 + (x - t) • z.2))
      ((φ r t z).2 - z.2) (uIcc t u) r := by
    intro r hr
    have a := thd_fst_hasDeriv (hφ.deriv t ht r (hW hr) z)
    have b : HasDerivAt (fun x : ℝ => z.1 + (x - t) • z.2) z.2 r := by
      have := (((hasDerivAt_id r).sub_const t).smul_const z.2).const_add z.1
      simpa using this
    exact (a.sub b).hasDerivWithinAt
  have hbd : ∀ r ∈ uIcc t u, ‖(φ r t z).2 - z.2‖ ≤ C * ‖u - t‖ := by
    intro r hr
    have hsub : uIcc r t ⊆ uIcc t u := uIcc_subset_uIcc hr (left_mem_uIcc)
    have h := thd_fl_speed hf hφ ht z (u := r) (v := t) (hsub.trans hW)
    rw [hφ.self t ht z] at h
    exact h.trans (mul_le_mul_of_nonneg_left (thd_fl_abs_sub_le_of_mem hr) hf.C_pos.le)
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => (φ x t z).1 - (z.1 + (x - t) • z.2)) (f' := fun r => (φ r t z).2 - z.2)
    (C := C * ‖u - t‖) hD hbd (convex_uIcc t u) (left_mem_uIcc) (right_mem_uIcc)
  have hDt : (φ t t z).1 - (z.1 + (t - t) • z.2) = 0 := by
    rw [hφ.self t ht z]; simp
  rw [hDt, sub_zero] at key
  exact key

/-- The pair bound: the derivative of the phase difference is `(1+C)`-bounded by the phase difference. -/
theorem thd_fl_pair_bound {C : ℝ} (hC : 0 ≤ C) (p q : Phase) (Ep Eq : Pos)
    (hE : ‖Ep - Eq‖ ≤ C * ‖p.1 - q.1‖) :
    ‖((p.2 - q.2, Ep - Eq) : Pos × Pos)‖ ≤ (1 + C) * ‖p - q‖ := by
  have h1 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := thd_snd_sub_le p q
  have h2 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := by rw [← Prod.fst_sub]; exact norm_fst_le _
  have h0 : 0 ≤ ‖p - q‖ := norm_nonneg _
  have h3 : 0 ≤ C * ‖p - q‖ := mul_nonneg hC h0
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · nlinarith
  · have := mul_le_mul_of_nonneg_left h2 hC
    nlinarith

/-- **Forward Lipschitz bound** of `phi u t` on phase space, for `t <= u` in the window. -/
theorem thd_fl_phase_lip_fwd (hf : FlowData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t u : ℝ} (ht : t ∈ paddedWindow T pad)
    (hcov : uIcc t u ⊆ paddedWindow T pad) (htu : t ≤ u) (z1 z2 : Phase) :
    ‖φ u t z1 - φ u t z2‖ ≤ Real.exp ((1 + C) * (u - t)) * ‖z1 - z2‖ := by
  have e : t + (u - t) = u := by ring
  have hcov' : Icc t (t + (u - t)) ⊆ paddedWindow T pad := by
    rw [e]; exact Icc_subset_uIcc.trans hcov
  have h := thd_flow_lip hf.C_pos.le (thd_fl_hEL hf) hφ ht hcov' (sub_nonneg.mpr htu) z1 z2 (u - t)
    ⟨sub_nonneg.mpr htu, le_rfl⟩
  rw [e] at h
  exact h

/-- **Backward Lipschitz bound** of `phi u t` on phase space, for `u <= t` in the window (Gronwall on the
reversed path `x |-> phi (t - x) t z`, whose derivative is minus the phase field). -/
theorem thd_fl_phase_lip_bwd (hf : FlowData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t u : ℝ} (ht : t ∈ paddedWindow T pad)
    (hcov : uIcc u t ⊆ paddedWindow T pad) (hut : u ≤ t) (z1 z2 : Phase) :
    ‖φ u t z1 - φ u t z2‖ ≤ Real.exp ((1 + C) * (t - u)) * ‖z1 - z2‖ := by
  have hW : ∀ x ∈ Icc (0 : ℝ) (t - u), t - x ∈ paddedWindow T pad := fun x hx =>
    hcov (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [hx.2], by linarith [hx.1]⟩))
  let g : ℝ → Phase := fun x => φ (t - x) t z1 - φ (t - x) t z2
  have hDg : ∀ x ∈ Icc (0 : ℝ) (t - u), HasDerivAt g
      (-(((φ (t - x) t z1).2, E f (t - x) (φ (t - x) t z1).1) -
        ((φ (t - x) t z2).2, E f (t - x) (φ (t - x) t z2).1))) x := by
    intro x hx
    have H1 := HasDerivAt.comp_const_sub t x (hφ.deriv t ht (t - x) (hW x hx) z1)
    have H2 := HasDerivAt.comp_const_sub t x (hφ.deriv t ht (t - x) (hW x hx) z2)
    exact (H1.sub H2).congr_deriv (by abel)
  have hcont : ContinuousOn g (Icc (0 : ℝ) (t - u)) :=
    fun x hx => (hDg x hx).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ico (0 : ℝ) (t - u), HasDerivWithinAt g
      (-(((φ (t - x) t z1).2, E f (t - x) (φ (t - x) t z1).1) -
        ((φ (t - x) t z2).2, E f (t - x) (φ (t - x) t z2).1))) (Ici x) x :=
    fun x hx => (hDg x (Ico_subset_Icc_self hx)).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico (0 : ℝ) (t - u),
      ‖-(((φ (t - x) t z1).2, E f (t - x) (φ (t - x) t z1).1) -
        ((φ (t - x) t z2).2, E f (t - x) (φ (t - x) t z2).1))‖ ≤ (1 + C) * ‖g x‖ + 0 := by
    intro x hx
    have hx' : t - x ∈ paddedWindow T pad := hW x (Ico_subset_Icc_self hx)
    have h := thd_fl_pair_bound hf.C_pos.le (φ (t - x) t z1) (φ (t - x) t z2)
      (E f (t - x) (φ (t - x) t z1).1) (E f (t - x) (φ (t - x) t z2).1)
      (thd_fl_hEL hf (t - x) hx' _ _)
    rw [norm_neg, Prod.mk_sub_mk, add_zero]
    exact h
  have hg0 : ‖g 0‖ ≤ ‖z1 - z2‖ := by
    simp [g, hφ.self t ht z1, hφ.self t ht z2]
  have hK : (1 + C) ≠ 0 := ne_of_gt (by linarith [hf.C_pos])
  have hb : (t - u) ∈ Icc (0 : ℝ) (t - u) := ⟨sub_nonneg.mpr hut, le_rfl⟩
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := g)
    (f' := fun x => -(((φ (t - x) t z1).2, E f (t - x) (φ (t - x) t z1).1) -
        ((φ (t - x) t z2).2, E f (t - x) (φ (t - x) t z2).1)))
    (δ := ‖z1 - z2‖) (K := 1 + C) (ε := 0) hcont hderiv hg0
    (fun x hx => hbound x hx) (t - u) hb
  rw [gronwallBound_of_K_ne_0 hK] at key
  have hgb : g (t - u) = φ u t z1 - φ u t z2 := by
    simp only [g, sub_sub_cancel]
  rw [hgb] at key
  simpa [mul_comm] using key

/-- The uniform window interval: `uIcc t u` lies in the window when both endpoints do. -/
theorem thd_fl_uIcc_sub {t u : ℝ} (ht : t ∈ paddedWindow T pad) (hu : u ∈ paddedWindow T pad) :
    uIcc t u ⊆ paddedWindow T pad := by
  intro r hr
  rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2]⟩
  · exact ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2]⟩

/-- **Phase Lipschitz bound** of `phi u t` on phase space, for all `u, t` in the padded window:
`||phi u t z1 - phi u t z2|| <= exp((1+C)|u-t|) ||z1 - z2||`. -/
theorem thd_fl_phase_lip (hf : FlowData T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t u : ℝ} (ht : t ∈ paddedWindow T pad)
    (hu : u ∈ paddedWindow T pad) (z1 z2 : Phase) :
    ‖φ u t z1 - φ u t z2‖ ≤ Real.exp ((1 + C) * |u - t|) * ‖z1 - z2‖ := by
  have hcov := thd_fl_uIcc_sub ht hu
  rcases le_total t u with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact thd_fl_phase_lip_fwd hf hφ ht hcov h z1 z2
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact thd_fl_phase_lip_bwd hf hφ ht (by rw [Set.uIcc_comm]; exact hcov) h z1 z2

end ChaosF.Thd
