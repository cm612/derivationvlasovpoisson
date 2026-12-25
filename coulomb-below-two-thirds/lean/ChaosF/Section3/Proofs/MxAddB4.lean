module

public import ChaosF.Section3.Proofs.MxAddB3

/-! # Part F, Section 3: `mixed_impulse`, internal forces in the additional test, the pair bound of one source (FILE MxAddB4, prefix `mxe_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

variable {N : ℕ}

namespace mxe_Good

variable {G : mxe_Fun} {M : ℕ} {x : mx_Par N} {C1 C5 C2 : ℝ}

lemma D_zero (h : mxe_Good G M x C1 C5 C2) (u : ℝ) (e j : Fin N) (ha : ¬mxe_act x u e j) :
    mxe_D G x u e j = 0 := by
  have hN1 := h.hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN1
  have hW1 := h.hW1
  have hε := h.hε
  have hhp' := h.hhp
  have hvs := h.hvs
  have hζD := h.hζ
  have hpw2 := h.hpw2
  have hC1 := h.hC1
  have hC5 := h.hC5
  have hC2 := h.hC2
  have hb1 := h.hb1
  have hb5 := h.hb5
  have hb2 := h.hb2
  have hWr : 0 < sc eWr N := h.Wr_pos
  have hW : 0 < sc eW N := mx_sc_pos _ N hNpos
  have hH : 0 < sc eH N := mx_sc_pos _ N hNpos
  have hWrW : sc eWr N ≤ sc eW N := h.WrW
  set W : ℝ := sc eW N with hWdef
  set Wr : ℝ := sc eWr N with hWrdef
  set H : ℝ := sc eH N with hHdef
  set Lg : ℝ := 1 + Real.log (1 + 8 * x.hh / x.D.ε) with hLgdef
  have hLg0 : 0 ≤ Lg := h.Lg_nonneg
  have hs2 : x.s2 = charge N / x.D.ε := rfl
  have hs20 : 0 ≤ x.s2 := h.s2_nonneg
  have hGam0 : ∀ v, 0 < x.Gam M v := fun v => h.Gam_pos v
  have hU0 : ∀ e j, 0 < mxe_U x u e j := h.U_pos u
  have hUW : ∀ e j, Wr ≤ mxe_U x u e j := fun e j => le_max_left _ _
  have hY0 : ∀ e j, 0 ≤ mxe_Y x M u e j := h.Y_nonneg u
  have hS0 : ∀ e j, 0 ≤ mxe_S0 x M C2 u e j := h.S0_nonneg u
  have hrel0 : ∀ e f, 0 ≤ mxe_rel x u e f := mxe_Good.rel_nonneg x h u
  have hpF0 : ∀ e f, 0 ≤ mxe_pF x u e f := mxe_Good.pF_nonneg x u
  have hKp : ∀ e f, Wr ≤ mxe_Kp x u e f := h.Kp_ge u
  have hrels := mxe_Good.rel_symm x u
  have hKps := mxe_Good.Kp_symm x u
  have h1 := hb1 (x.xr u e j) (x.vr u e j)
  rw [if_neg (show ¬(‖x.xr u e j‖ ≤ 2 * mx_pw x.hh x.A0 x.bb W (x.vr u e j) ∧ ‖x.vr u e j‖ ≤ 2 * W) from ha),
    mul_zero] at h1
  exact norm_le_zero_iff.1 h1

lemma cr_le (h : mxe_Good G M x C1 C5 C2) (u : ℝ) (e j : Fin N) :
    mx_c (sc eWr N) (x.vr u e j) ≤ 1 / mxe_U x u e j ^ 2 := by
  have hN1 := h.hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN1
  have hW1 := h.hW1
  have hε := h.hε
  have hhp' := h.hhp
  have hvs := h.hvs
  have hζD := h.hζ
  have hpw2 := h.hpw2
  have hC1 := h.hC1
  have hC5 := h.hC5
  have hC2 := h.hC2
  have hb1 := h.hb1
  have hb5 := h.hb5
  have hb2 := h.hb2
  have hWr : 0 < sc eWr N := h.Wr_pos
  have hW : 0 < sc eW N := mx_sc_pos _ N hNpos
  have hH : 0 < sc eH N := mx_sc_pos _ N hNpos
  have hWrW : sc eWr N ≤ sc eW N := h.WrW
  set W : ℝ := sc eW N with hWdef
  set Wr : ℝ := sc eWr N with hWrdef
  set H : ℝ := sc eH N with hHdef
  set Lg : ℝ := 1 + Real.log (1 + 8 * x.hh / x.D.ε) with hLgdef
  have hLg0 : 0 ≤ Lg := h.Lg_nonneg
  have hs2 : x.s2 = charge N / x.D.ε := rfl
  have hs20 : 0 ≤ x.s2 := h.s2_nonneg
  have hGam0 : ∀ v, 0 < x.Gam M v := fun v => h.Gam_pos v
  have hU0 : ∀ e j, 0 < mxe_U x u e j := h.U_pos u
  have hUW : ∀ e j, Wr ≤ mxe_U x u e j := fun e j => le_max_left _ _
  have hY0 : ∀ e j, 0 ≤ mxe_Y x M u e j := h.Y_nonneg u
  have hS0 : ∀ e j, 0 ≤ mxe_S0 x M C2 u e j := h.S0_nonneg u
  have hrel0 : ∀ e f, 0 ≤ mxe_rel x u e f := mxe_Good.rel_nonneg x h u
  have hpF0 : ∀ e f, 0 ≤ mxe_pF x u e f := mxe_Good.pF_nonneg x u
  have hKp : ∀ e f, Wr ≤ mxe_Kp x u e f := h.Kp_ge u
  have hrels := mxe_Good.rel_symm x u
  have hKps := mxe_Good.Kp_symm x u
  unfold mx_c
  rw [one_div]
  refine inv_anti₀ (pow_pos (hU0 e j) 2) ?_
  simp only [mxe_U]
  rcases max_cases Wr ‖x.vr u e j‖ with h | h <;> rw [h.1] <;>
    nlinarith [sq_nonneg Wr, sq_nonneg ‖x.vr u e j‖]

lemma D_base (h : mxe_Good G M x C1 C5 C2) (u : ℝ) (e j : Fin N) :
    ‖mxe_D G x u e j‖ ≤ C1 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 / mxe_U x u e j ^ 2 := by
  have hN1 := h.hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN1
  have hW1 := h.hW1
  have hε := h.hε
  have hhp' := h.hhp
  have hvs := h.hvs
  have hζD := h.hζ
  have hpw2 := h.hpw2
  have hC1 := h.hC1
  have hC5 := h.hC5
  have hC2 := h.hC2
  have hb1 := h.hb1
  have hb5 := h.hb5
  have hb2 := h.hb2
  have hWr : 0 < sc eWr N := h.Wr_pos
  have hW : 0 < sc eW N := mx_sc_pos _ N hNpos
  have hH : 0 < sc eH N := mx_sc_pos _ N hNpos
  have hWrW : sc eWr N ≤ sc eW N := h.WrW
  set W : ℝ := sc eW N with hWdef
  set Wr : ℝ := sc eWr N with hWrdef
  set H : ℝ := sc eH N with hHdef
  set Lg : ℝ := 1 + Real.log (1 + 8 * x.hh / x.D.ε) with hLgdef
  have hLg0 : 0 ≤ Lg := h.Lg_nonneg
  have hs2 : x.s2 = charge N / x.D.ε := rfl
  have hs20 : 0 ≤ x.s2 := h.s2_nonneg
  have hGam0 : ∀ v, 0 < x.Gam M v := fun v => h.Gam_pos v
  have hU0 : ∀ e j, 0 < mxe_U x u e j := h.U_pos u
  have hUW : ∀ e j, Wr ≤ mxe_U x u e j := fun e j => le_max_left _ _
  have hY0 : ∀ e j, 0 ≤ mxe_Y x M u e j := h.Y_nonneg u
  have hS0 : ∀ e j, 0 ≤ mxe_S0 x M C2 u e j := h.S0_nonneg u
  have hrel0 : ∀ e f, 0 ≤ mxe_rel x u e f := mxe_Good.rel_nonneg x h u
  have hpF0 : ∀ e f, 0 ≤ mxe_pF x u e f := mxe_Good.pF_nonneg x u
  have hKp : ∀ e f, Wr ≤ mxe_Kp x u e f := h.Kp_ge u
  have hrels := mxe_Good.rel_symm x u
  have hKps := mxe_Good.Kp_symm x u
  have hcr : ∀ e j, mx_c Wr (x.vr u e j) ≤ 1 / mxe_U x u e j ^ 2 := h.cr_le u
  have h1 := hb1 (x.xr u e j) (x.vr u e j)
  refine h1.trans ?_
  have hc0' : 0 ≤ mx_c Wr (x.vr u e j) := by unfold mx_c; positivity
  have hG1 : mx_Gam x.vs W M (x.vr u e j) ≤ 1 := mxe_Gam_le_one hvs M _
  have hG0' : 0 ≤ mx_Gam x.vs W M (x.vr u e j) := (mx_Gam_pos hW hvs M _).le
  rw [Real.sq_sqrt hc0']
  have h2 : C1 * Lg * x.s2 * mx_Gam x.vs W M (x.vr u e j) * mx_c Wr (x.vr u e j) ≤
      C1 * Lg * x.s2 * 1 * (1 / mxe_U x u e j ^ 2) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hG1 ?_) (hcr e j) hc0' ?_
    · exact mul_nonneg (mul_nonneg hC1 hLg0) hs20
    · exact mul_nonneg (mul_nonneg (mul_nonneg hC1 hLg0) hs20) zero_le_one
  refine le_trans (mul_le_of_le_one_right ?_ (by split_ifs <;> norm_num)) (h2.trans (le_of_eq (by ring)))
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC1 hLg0) hs20) hG0') hc0'

lemma D_vel (h : mxe_Good G M x C1 C5 C2) (u : ℝ) (y : Pos) (e j : Fin N) (v' : Pos)
    (hv : ‖v' - x.vr u e j‖ ≤ mxe_U x u e j / 100) :
    ‖fderiv ℝ (fun w => G x.vs (sc eW N) (sc eWr N) x.hh x.A0 x.bb x.D.ε x.s2 y w) (x.vr u e j) -
        fderiv ℝ (fun w => G x.vs (sc eW N) (sc eWr N) x.hh x.A0 x.bb x.D.ε x.s2 y w) v'‖ ≤
      8 * C5 * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * x.s2 / mxe_U x u e j ^ 3 * ‖x.vr u e j - v'‖ := by
  have hN1 := h.hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN1
  have hW1 := h.hW1
  have hε := h.hε
  have hhp' := h.hhp
  have hvs := h.hvs
  have hζD := h.hζ
  have hpw2 := h.hpw2
  have hC1 := h.hC1
  have hC5 := h.hC5
  have hC2 := h.hC2
  have hb1 := h.hb1
  have hb5 := h.hb5
  have hb2 := h.hb2
  have hWr : 0 < sc eWr N := h.Wr_pos
  have hW : 0 < sc eW N := mx_sc_pos _ N hNpos
  have hH : 0 < sc eH N := mx_sc_pos _ N hNpos
  have hWrW : sc eWr N ≤ sc eW N := h.WrW
  set W : ℝ := sc eW N with hWdef
  set Wr : ℝ := sc eWr N with hWrdef
  set H : ℝ := sc eH N with hHdef
  set Lg : ℝ := 1 + Real.log (1 + 8 * x.hh / x.D.ε) with hLgdef
  have hLg0 : 0 ≤ Lg := h.Lg_nonneg
  have hs2 : x.s2 = charge N / x.D.ε := rfl
  have hs20 : 0 ≤ x.s2 := h.s2_nonneg
  have hGam0 : ∀ v, 0 < x.Gam M v := fun v => h.Gam_pos v
  have hU0 : ∀ e j, 0 < mxe_U x u e j := h.U_pos u
  have hUW : ∀ e j, Wr ≤ mxe_U x u e j := fun e j => le_max_left _ _
  have hY0 : ∀ e j, 0 ≤ mxe_Y x M u e j := h.Y_nonneg u
  have hS0 : ∀ e j, 0 ≤ mxe_S0 x M C2 u e j := h.S0_nonneg u
  have hrel0 : ∀ e f, 0 ≤ mxe_rel x u e f := mxe_Good.rel_nonneg x h u
  have hpF0 : ∀ e f, 0 ≤ mxe_pF x u e f := mxe_Good.pF_nonneg x u
  have hKp : ∀ e f, Wr ≤ mxe_Kp x u e f := h.Kp_ge u
  have hrels := mxe_Good.rel_symm x u
  have hKps := mxe_Good.Kp_symm x u
  have hUe := hU0 e j
  have h := hb5 (2 / mxe_U x u e j) y (x.vr u e j) v' (fun θ hθ => by
    set w := x.vr u e j + θ • (v' - x.vr u e j) with hw
    have hθv : ‖θ • (v' - x.vr u e j)‖ ≤ mxe_U x u e j / 100 := by
      rw [norm_smul, Real.norm_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans hv
    have hkey : mxe_U x u e j ^ 2 / 4 ≤ Wr ^ 2 + ‖w‖ ^ 2 := by
      rcases le_total ‖x.vr u e j‖ Wr with h | h
      · have e1 : mxe_U x u e j = Wr := max_eq_left h
        rw [e1]; nlinarith [sq_nonneg ‖w‖, sq_nonneg Wr]
      · have e1 : mxe_U x u e j = ‖x.vr u e j‖ := (show mxe_U x u e j = ‖x.vr u e j‖ from max_eq_right h)
        have h1 : ‖x.vr u e j‖ ≤ ‖w‖ + ‖θ • (v' - x.vr u e j)‖ := by
          have := norm_sub_le w (θ • (v' - x.vr u e j))
          rwa [hw, add_sub_cancel_right] at this
        have h2 : mxe_U x u e j / 2 ≤ ‖w‖ := by linarith
        have h3 := pow_le_pow_left₀ (by positivity) h2 2
        nlinarith [sq_nonneg Wr]
    have hc : mx_c Wr w ≤ (2 / mxe_U x u e j) ^ 2 := by
      unfold mx_c
      rw [show (2 / mxe_U x u e j) ^ 2 = (mxe_U x u e j ^ 2 / 4)⁻¹ by field_simp; norm_num]
      exact inv_anti₀ (by positivity) hkey
    calc √(mx_c Wr w) ≤ √((2 / mxe_U x u e j) ^ 2) := Real.sqrt_le_sqrt hc
      _ = 2 / mxe_U x u e j := Real.sqrt_sq (by positivity))
  refine h.trans (le_of_eq ?_)
  ring

lemma force_norm (x : mx_Par N) (u : ℝ) (e f : Fin N) : ‖mxe_Fv x u e f‖ = mxe_pF x u e f := by
  unfold mxe_Fv
  rw [norm_smul, Real.norm_of_nonneg (sv_charge_nonneg N)]
  rfl

lemma force_neg (x : mx_Par N) (u : ℝ) (e f : Fin N) : mxe_Fv x u f e = -mxe_Fv x u e f := by
  unfold mxe_Fv
  rw [← neg_sub (x.D.γ u e).1, sv_coreForce_neg, smul_neg]

set_option maxHeartbeats 600000 in
lemma spatial (h : mxe_Good G M x C1 C5 C2) (u : ℝ) (e f j : Fin N) (hτ : u < x.tau j) (hac : mxe_act x u e j) :
    -((mxe_D G x u e j) (mxe_Fv x u e f) -
      fderiv ℝ (fun w => G x.vs (sc eW N) (sc eWr N) x.hh x.A0 x.bb x.D.ε x.s2 (x.xr u f j) w) (x.vr u e j)
        (mxe_Fv x u e f)) ≤ mxe_S0 x M C2 u e j := by
  have hN1 := h.hN
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN1
  have hW1 := h.hW1
  have hε := h.hε
  have hhp' := h.hhp
  have hvs := h.hvs
  have hζD := h.hζ
  have hpw2 := h.hpw2
  have hC1 := h.hC1
  have hC5 := h.hC5
  have hC2 := h.hC2
  have hb1 := h.hb1
  have hb5 := h.hb5
  have hb2 := h.hb2
  have hWr : 0 < sc eWr N := h.Wr_pos
  have hW : 0 < sc eW N := mx_sc_pos _ N hNpos
  have hH : 0 < sc eH N := mx_sc_pos _ N hNpos
  have hWrW : sc eWr N ≤ sc eW N := h.WrW
  set W : ℝ := sc eW N with hWdef
  set Wr : ℝ := sc eWr N with hWrdef
  set H : ℝ := sc eH N with hHdef
  set Lg : ℝ := 1 + Real.log (1 + 8 * x.hh / x.D.ε) with hLgdef
  have hLg0 : 0 ≤ Lg := h.Lg_nonneg
  have hs2 : x.s2 = charge N / x.D.ε := rfl
  have hs20 : 0 ≤ x.s2 := h.s2_nonneg
  have hGam0 : ∀ v, 0 < x.Gam M v := fun v => h.Gam_pos v
  have hU0 : ∀ e j, 0 < mxe_U x u e j := h.U_pos u
  have hUW : ∀ e j, Wr ≤ mxe_U x u e j := fun e j => le_max_left _ _
  have hY0 : ∀ e j, 0 ≤ mxe_Y x M u e j := h.Y_nonneg u
  have hS0 : ∀ e j, 0 ≤ mxe_S0 x M C2 u e j := h.S0_nonneg u
  have hrel0 : ∀ e f, 0 ≤ mxe_rel x u e f := mxe_Good.rel_nonneg x h u
  have hpF0 : ∀ e f, 0 ≤ mxe_pF x u e f := mxe_Good.pF_nonneg x u
  have hKp : ∀ e f, Wr ≤ mxe_Kp x u e f := h.Kp_ge u
  have hrels := mxe_Good.rel_symm x u
  have hKps := mxe_Good.Kp_symm x u
  obtain ⟨φ, hφ0, hφ, hφb⟩ := mxe_force_dir hζD hε N ((x.D.γ u e).1 - (x.D.γ u f).1)
  have hd : (x.D.γ u e).1 - (x.D.γ u f).1 = x.xr u e j - x.xr u f j := by
    unfold mx_Par.xr; abel
  have hFv : mxe_Fv x u e f = φ • (x.xr u e j - x.xr u f j) := by
    unfold mxe_Fv; rw [hφ, hd]
  have h2b := hb2 (8 * x.s2) φ (x.xr u e j) (x.xr u f j) (x.vr u e j) (by positivity) hφ0
    (by rw [← hd, hs2]; exact hφb)
  rw [if_pos hac.2, mul_one, ← hFv] at h2b
  have hpw := hpw2 _ hac.2
  have hT := mxe_Tq_le x.hh x.A0 x.bb W Wr x.D.ε (mxe_U x u e j) (x.xr u e j) (x.xr u f j) (x.vr u e j)
    hWr hhp' (h.cr_le u e j) (hU0 e j) hpw
  have hG0' : 0 ≤ mx_Gam x.vs W M (x.vr u e j) := (mx_Gam_pos hW hvs M _).le
  -- the first summand of the bracket against `qs + qe`
  have hmain : x.s2 * mx_Gam x.vs W M (x.vr u e j) *
      (‖x.vr u e j‖ ^ 2 * mx_c Wr (x.vr u e j) ^ 2 / (x.D.ε + ‖x.xr u e j‖) *
        (if ‖x.xr u e j‖ ≤ x.pwv (x.vr u e j) then 1 else 0)) ≤ 2 / mxe_U x u e j ^ 2 * mxe_Y x M u e j := by
    have hsl := mxe_sum_lower x.vs W Wr M (x.vr u e j) hW hWr hWrW hvs
    set v := x.vr u e j with hv
    set I : ℝ := (if ‖x.xr u e j‖ ≤ x.pwv v then 1 else 0) with hI
    have hI0 : 0 ≤ I := by rw [hI]; split_ifs <;> norm_num
    set d : ℝ := x.D.ε + ‖x.xr u e j‖ with hd'
    have hd0 : 0 < d := by positivity
    have hc0' : 0 ≤ mx_c Wr v := by unfold mx_c; positivity
    have eY : mxe_Y x M u e j = x.s2 * ‖v‖ ^ 2 / d * I *
        (mx_c W v * mx_Gam x.vs W M v +
          mx_h (‖v‖ ^ 2 / W ^ 2) * mx_Gam x.vs W M v * (mx_c Wr v - mx_c W v)) := by
      simp only [mxe_Y, mx_Par.qs, mx_Par.qe, if_pos hτ, mx_Par.F2, mx_Par.Gam, ← hv, ← hWdef, ← hWrdef,
        ← hd', ← hI]
      ring
    rw [eY]
    have hB : 0 ≤ x.s2 * ‖v‖ ^ 2 / d * I := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsl hB
    have h2 := mul_le_mul_of_nonneg_left (h.cr_le u e j) (mul_nonneg hB (mul_nonneg hc0' hG0'))
    rw [← hv] at h2
    calc x.s2 * mx_Gam x.vs W M v * (‖v‖ ^ 2 * mx_c Wr v ^ 2 / d * I)
        = x.s2 * ‖v‖ ^ 2 / d * I * (mx_c Wr v * mx_Gam x.vs W M v) * mx_c Wr v := by ring
      _ ≤ x.s2 * ‖v‖ ^ 2 / d * I * (mx_c Wr v * mx_Gam x.vs W M v) * (1 / mxe_U x u e j ^ 2) := by
          have e1 : x.s2 * ‖v‖ ^ 2 / d * I * (mx_c Wr v * mx_Gam x.vs W M v) * mx_c Wr v =
              x.s2 * ‖v‖ ^ 2 / d * I * (mx_c Wr v * mx_Gam x.vs W M v) * mx_c Wr v := rfl
          exact h2
      _ ≤ x.s2 * ‖v‖ ^ 2 / d * I * (2 * (mx_c W v * mx_Gam x.vs W M v +
            mx_h (‖v‖ ^ 2 / W ^ 2) * mx_Gam x.vs W M v * (mx_c Wr v - mx_c W v))) * (1 / mxe_U x u e j ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hneg : -((mxe_D G x u e j) (mxe_Fv x u e f) -
        fderiv ℝ (fun w => G x.vs W Wr x.hh x.A0 x.bb x.D.ε x.s2 (x.xr u f j) w) (x.vr u e j)
          (mxe_Fv x u e f)) ≤
      C2 * Lg * x.s2 * (8 * x.s2) * mx_Gam x.vs W M (x.vr u e j) *
        mxe_Tq x.hh x.A0 x.bb W Wr x.D.ε (x.xr u e j) (x.xr u f j) (x.vr u e j) := by
    have h' := neg_le_neg h2b
    rw [neg_mul, neg_neg] at h'
    exact h'
  refine hneg.trans ?_
  have h8 : 0 ≤ 8 * C2 * Lg * x.s2 := mul_nonneg (mul_nonneg (by positivity) hLg0) hs20
  have hT' := mul_le_mul_of_nonneg_left hT (mul_nonneg hs20 hG0')
  rw [mul_add] at hT'
  have hY := hY0 e j
  have hrest : 0 ≤ x.s2 / x.hh * mx_Gam x.vs W M (x.vr u e j) :=
    mul_nonneg (div_nonneg hs20 hhp'.le) hG0'
  have e3 : x.s2 * mx_Gam x.vs W M (x.vr u e j) * (1 / (mxe_U x u e j ^ 2 * x.hh)) =
      (x.s2 / x.hh * mx_Gam x.vs W M (x.vr u e j)) / mxe_U x u e j ^ 2 := by
    field_simp
  have hsum2 : x.s2 * mx_Gam x.vs W M (x.vr u e j) *
        mxe_Tq x.hh x.A0 x.bb W Wr x.D.ε (x.xr u e j) (x.xr u f j) (x.vr u e j) ≤
      2 / mxe_U x u e j ^ 2 * (mxe_Y x M u e j + x.s2 / x.hh * mx_Gam x.vs W M (x.vr u e j)) := by
    refine hT'.trans ?_
    rw [e3, mul_add]
    refine add_le_add hmain ?_
    rw [div_mul_eq_mul_div 2 (mxe_U x u e j ^ 2)]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have := mul_le_mul_of_nonneg_left hsum2 h8
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · ring
  · simp only [mxe_S0, mx_Par.Gam]; rw [← hWdef]; ring

end mxe_Good

end ChaosF.Proofs
