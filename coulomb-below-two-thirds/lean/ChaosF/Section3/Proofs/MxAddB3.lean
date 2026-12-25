module

public import ChaosF.Section3.Proofs.MxAddB2

/-! # Part F, Section 3: `mixed_impulse`, internal forces in the additional test, the pair bound of one application (FILE MxAddB3, prefix `mxe_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

variable {N : ℕ}

lemma mxe_sc_le {a b : ℝ} {N : ℕ} (hN : 1 ≤ (N : ℝ)) (h : a ≤ b) : sc a N ≤ sc b N :=
  Real.rpow_le_rpow_of_exponent_le hN h

lemma mxe_sub_apply (A B : Pos →L[ℝ] ℝ) (k : Pos) : (A - B) k = A k - B k := rfl

lemma mxe_Gam_le_one {vs W : ℝ} (hvs : 0 ≤ vs) (M : ℕ) (v : Pos) : mx_Gam vs W M v ≤ 1 := by
  unfold mx_Gam
  have h : (1 : ℝ) ≤ 1 + vs ^ 2 * (W ^ 2 + ‖v‖ ^ 2) := by
    have := mul_nonneg (sq_nonneg vs) (by positivity : (0 : ℝ) ≤ W ^ 2 + ‖v‖ ^ 2)
    linarith
  exact inv_le_one_of_one_le₀ (one_le_pow₀ h)

/-- `max(W_r, |v_ej|)`. -/
noncomputable def mxe_U (x : mx_Par N) (u : ℝ) (e j : Fin N) : ℝ := max (sc eWr N) ‖x.vr u e j‖
/-- The source `j` is active at the particle `e`. -/
def mxe_act (x : mx_Par N) (u : ℝ) (e j : Fin N) : Prop :=
  ‖x.xr u e j‖ ≤ 2 * x.pwv (x.vr u e j) ∧ ‖x.vr u e j‖ ≤ 2 * sc eW N
noncomputable def mxe_rel (x : mx_Par N) (u : ℝ) (e f : Fin N) : ℝ := Sparse.relSize x.D.par.H (x.D.γ u e) (x.D.γ u f)
noncomputable def mxe_Kp (x : mx_Par N) (u : ℝ) (e f : Fin N) : ℝ :=
  Sparse.pairLevel x.D.par x.A (x.H.entry x.D) x.D.γ u e f
noncomputable def mxe_pF (x : mx_Par N) (u : ℝ) (e f : Fin N) : ℝ := Sparse.pairF x.D.ζ x.D.par.ε (x.D.γ u) e f
noncomputable def mxe_Y (x : mx_Par N) (M : ℕ) (u : ℝ) (e j : Fin N) : ℝ := x.qs M u e j + x.qe M u e j
/-- The bound of the spatial difference at an active point. -/
noncomputable def mxe_S0 (x : mx_Par N) (M : ℕ) (C2 : ℝ) (u : ℝ) (e j : Fin N) : ℝ :=
  16 * C2 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / mxe_U x u e j ^ 2) *
    (mxe_Y x M u e j + x.s2 / x.hh * x.Gam M (x.vr u e j))
/-- The part of the pair bound which goes into the sparse sum. -/
noncomputable def mxe_Q (x : mx_Par N) (Cq R0 : ℝ) (u : ℝ) (e f : Fin N) : ℝ :=
  if mxe_Kp x u e f ≤ R0 then
    Cq * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * (x.s2 / sc eWr N) *
      (mxe_pF x u e f * min (mxe_rel x u e f) (mxe_Kp x u e f) / mxe_Kp x u e f ^ 2)
  else 0

/-- The facts of one application which the pointwise bounds use. -/
structure mxe_Good (G : mxe_Fun) (M : ℕ) (x : mx_Par N) (C1 C5 C2 : ℝ) : Prop where
  hN : 1 ≤ (N : ℝ)
  hε : 0 < x.D.ε
  hhp : 0 < x.hh
  hA0 : 0 ≤ x.A0
  hbp : 0 < x.bb
  hvs : 0 ≤ x.vs
  hvsW : x.vs * sc eW N ≤ 1
  hW1 : sc eW N ≤ 1
  hζ : Cutoff x.D.ζ
  hpw2 : ∀ v : Pos, ‖v‖ ≤ 2 * sc eW N → 2 * x.hh ≤ x.pwv v
  hC1 : 0 ≤ C1
  hC5 : 0 ≤ C5
  hC2 : 0 ≤ C2
  hb1 : ∀ y v : Pos, ‖fderiv ℝ (fun u => G x.vs (sc eW N) (sc eWr N) x.hh x.A0 x.bb x.D.ε x.s2 y u) v‖ ≤
    C1 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * mx_Gam x.vs (sc eW N) M v * √(mx_c (sc eWr N) v) ^ 2 *
      (if ‖y‖ ≤ 2 * mx_pw x.hh x.A0 x.bb (sc eW N) v ∧ ‖v‖ ≤ 2 * sc eW N then 1 else 0)
  hb5 : ∀ (κ : ℝ) (y v v' : Pos), (∀ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 → √(mx_c (sc eWr N) (v + θ • (v' - v))) ≤ κ) →
    ‖fderiv ℝ (fun u => G x.vs (sc eW N) (sc eWr N) x.hh x.A0 x.bb x.D.ε x.s2 y u) v -
        fderiv ℝ (fun u => G x.vs (sc eW N) (sc eWr N) x.hh x.A0 x.bb x.D.ε x.s2 y u) v'‖ ≤
      C5 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * κ ^ 3 * ‖v - v'‖
  hb2 : ∀ (κ₀ φ : ℝ) (y y' v : Pos), 0 ≤ κ₀ → 0 ≤ φ → φ * ‖y - y'‖ ^ 2 ≤ κ₀ →
    -(C2 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 * κ₀ * mx_Gam x.vs (sc eW N) M v *
          (if ‖v‖ ≤ 2 * sc eW N then 1 else 0)) * mxe_Tq x.hh x.A0 x.bb (sc eW N) (sc eWr N) x.D.ε y y' v ≤
      fderiv ℝ (fun u => G x.vs (sc eW N) (sc eWr N) x.hh x.A0 x.bb x.D.ε x.s2 y u) v (φ • (y - y')) -
        fderiv ℝ (fun u => G x.vs (sc eW N) (sc eWr N) x.hh x.A0 x.bb x.D.ε x.s2 y' u) v (φ • (y - y'))

namespace mxe_Good

variable {G : mxe_Fun} {M : ℕ} {x : mx_Par N} {C1 C5 C2 : ℝ}

lemma Wr_pos (h : mxe_Good G M x C1 C5 C2) : 0 < sc eWr N := mx_sc_pos _ N (lt_of_lt_of_le one_pos h.hN)

lemma WrW (h : mxe_Good G M x C1 C5 C2) : sc eWr N ≤ sc eW N := mxe_sc_le h.hN (by norm_num [eWr, eW, eta])

lemma s2_nonneg (h : mxe_Good G M x C1 C5 C2) : 0 ≤ x.s2 := div_nonneg (sv_charge_nonneg N) h.hε.le

lemma Lg_nonneg (h : mxe_Good G M x C1 C5 C2) : 0 ≤ 1 + Real.log (1 + 8 * x.hh / x.D.ε) := by
  have := mx_log_nonneg h.hε (ρ := 8 * x.hh) (by linarith [h.hhp])
  linarith

lemma Gam_pos (h : mxe_Good G M x C1 C5 C2) (v : Pos) : 0 < x.Gam M v :=
  mx_Gam_pos (mx_sc_pos _ N (lt_of_lt_of_le one_pos h.hN)) h.hvs M v

lemma qs_nonneg (h : mxe_Good G M x C1 C5 C2) (u : ℝ) (i j : Fin N) : 0 ≤ x.qs M u i j := by
  have := (h.Gam_pos (x.vr u i j)).le
  have := h.hε
  have := h.s2_nonneg
  have hc : 0 ≤ mx_c (sc eW N) (x.vr u i j) := by unfold mx_c; positivity
  unfold mx_Par.qs
  refine mul_nonneg (div_nonneg ?_ (by positivity)) (by split_ifs <;> norm_num)
  positivity

lemma qe_nonneg (h : mxe_Good G M x C1 C5 C2) (u : ℝ) (i j : Fin N) : 0 ≤ x.qe M u i j := by
  have hcc : mx_c (sc eW N) (x.vr u i j) ≤ mx_c (sc eWr N) (x.vr u i j) := by
    have := h.Wr_pos
    unfold mx_c
    refine inv_anti₀ (by positivity) ?_
    nlinarith [pow_le_pow_left₀ this.le h.WrW 2]
  have hF : 0 ≤ x.F2 M (x.vr u i j) := by
    unfold mx_Par.F2
    exact mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (h.Gam_pos _).le) (sub_nonneg.2 hcc)
  have := h.s2_nonneg
  have := h.hε
  unfold mx_Par.qe
  split_ifs
  · positivity
  · simp
  · exact le_rfl

lemma Y_nonneg (h : mxe_Good G M x C1 C5 C2) (u : ℝ) (e j : Fin N) : 0 ≤ mxe_Y x M u e j :=
  add_nonneg (h.qs_nonneg _ _ _) (h.qe_nonneg _ _ _)

lemma U_pos (h : mxe_Good G M x C1 C5 C2) (u : ℝ) (e j : Fin N) : 0 < mxe_U x u e j :=
  lt_of_lt_of_le h.Wr_pos (le_max_left _ _)

lemma S0_nonneg (h : mxe_Good G M x C1 C5 C2) (u : ℝ) (e j : Fin N) : 0 ≤ mxe_S0 x M C2 u e j := by
  have := h.hC2
  unfold mxe_S0
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h.Lg_nonneg) (div_nonneg h.s2_nonneg (sq_nonneg _)))
    (add_nonneg (h.Y_nonneg _ _ _) (mul_nonneg (div_nonneg h.s2_nonneg h.hhp.le) (h.Gam_pos _).le))

lemma pF_nonneg (x : mx_Par N) (u : ℝ) (e f : Fin N) : 0 ≤ mxe_pF x u e f :=
  mul_nonneg (sv_charge_nonneg N) (norm_nonneg _)

lemma rel_nonneg (x : mx_Par N) (h : mxe_Good G M x C1 C5 C2) (u : ℝ) (e f : Fin N) : 0 ≤ mxe_rel x u e f :=
  sm_relSize_nonneg (show 0 < sc eH N from mx_sc_pos _ N (lt_of_lt_of_le one_pos h.hN)) _ _

lemma Kp_ge (h : mxe_Good G M x C1 C5 C2) (u : ℝ) (e f : Fin N) : sc eWr N ≤ mxe_Kp x u e f := by
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos h.hN
  have hlev : ∀ z, sc eWr N ≤ Sparse.level x.D.par x.A (x.H.entry x.D) x.D.γ u z := fun z =>
    sl_ge x.D.par x.A (x.H.entry x.D) x.D.γ u z h.Wr_pos (mx_sc_pos _ N hN0)
      (mul_pos (mx_sc_pos _ N hN0) (mx_sc_pos _ N hN0))
  exact le_min (hlev _) (hlev _)

lemma Q_nonneg (h : mxe_Good G M x C1 C5 C2) {Cq : ℝ} (hCq : 0 ≤ Cq) (R0 u : ℝ) (e f : Fin N) :
    0 ≤ mxe_Q x Cq R0 u e f := by
  unfold mxe_Q
  split_ifs
  · have h1 : 0 ≤ mxe_Kp x u e f := h.Wr_pos.le.trans (h.Kp_ge u e f)
    have : 0 ≤ mxe_pF x u e f * min (mxe_rel x u e f) (mxe_Kp x u e f) / mxe_Kp x u e f ^ 2 :=
      div_nonneg (mul_nonneg (pF_nonneg x u e f) (le_min (rel_nonneg x h u e f) h1)) (sq_nonneg _)
    exact mul_nonneg (mul_nonneg (mul_nonneg hCq h.Lg_nonneg) (div_nonneg h.s2_nonneg h.Wr_pos.le)) this
  · exact le_rfl

lemma rel_symm (x : mx_Par N) (u : ℝ) (e f : Fin N) : mxe_rel x u e f = mxe_rel x u f e := by
  simp only [mxe_rel, Sparse.relSize, norm_sub_rev]

lemma Kp_symm (x : mx_Par N) (u : ℝ) (e f : Fin N) : mxe_Kp x u e f = mxe_Kp x u f e := min_comm _ _

lemma pF_symm (x : mx_Par N) (u : ℝ) (e f : Fin N) : mxe_pF x u e f = mxe_pF x u f e := by
  simp only [mxe_pF, Sparse.pairF]
  rw [← neg_sub (x.D.γ u f).1, sv_coreForce_neg, norm_neg]

lemma Q_symm (x : mx_Par N) (Cq R0 u : ℝ) (e f : Fin N) : mxe_Q x Cq R0 u e f = mxe_Q x Cq R0 u f e := by
  simp only [mxe_Q, Kp_symm x u e f, pF_symm x u e f, rel_symm x u e f]

lemma Q_diag (x : mx_Par N) (Cq R0 u : ℝ) (e : Fin N) : mxe_Q x Cq R0 u e e = 0 := by
  have : mxe_pF x u e e = 0 := by simp [mxe_pF, Sparse.pairF, coreForce]
  simp [mxe_Q, this]

end mxe_Good

end ChaosF.Proofs
