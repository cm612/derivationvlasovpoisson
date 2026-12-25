module

public import ChaosF.Section3.Proofs.MxAddB4

/-! # Part F, Section 3: `mixed_impulse`, internal forces in the additional test, the two orientations of a pair (FILE MxAddB4P, prefix `mxe_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

variable {N : ℕ}

namespace mxe_Good

variable {G : mxe_Fun} {M : ℕ} {x : mx_Par N} {C1 C5 C2 : ℝ}

set_option maxHeartbeats 600000 in
lemma pair (h : mxe_Good G M x C1 C5 C2) (u : ℝ) (i l j : Fin N) (hτ : u < x.tau j) (C0 Cq R0 : ℝ) (hC01 : 1 ≤ C0)
    (hCqdef : Cq = 100 * C0 ^ 2 * (C1 + 8 * C5))
    (hKi : mxe_act x u i j → mxe_Kp x u i l ≤ C0 * mxe_U x u i j ∧ mxe_Kp x u i l ≤ R0)
    (hKl : mxe_act x u l j → mxe_Kp x u i l ≤ C0 * mxe_U x u l j ∧ mxe_Kp x u i l ≤ R0) :
    -(mxe_D G x u i j (mxe_Fv x u i l) - mxe_D G x u l j (mxe_Fv x u i l)) ≤
      (if mxe_act x u i j then (if mxe_rel x u i l ≤ mxe_U x u i j then mxe_S0 x M C2 u i j else 0) +
          mxe_Q x Cq R0 u i l else 0) +
        (if mxe_act x u l j then (if mxe_rel x u l i ≤ mxe_U x u l j then mxe_S0 x M C2 u l j else 0) +
          mxe_Q x Cq R0 u l i else 0) := by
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
  have hC00 : 0 ≤ C0 := zero_le_one.trans hC01
  set Fv := mxe_Fv x u i l with hFvdef
  have hvel0 : ∀ e : Fin N, 0 ≤ 8 * C5 * Lg * x.s2 * mxe_rel x u i l / mxe_U x u e j ^ 3 * mxe_pF x u i l := by
    intro e
    have := hrel0 i l
    have := hpF0 i l
    have := (hU0 e j).le
    have h1 : 0 ≤ 8 * C5 * Lg * x.s2 := mul_nonneg (mul_nonneg (by positivity) hLg0) hs20
    exact mul_nonneg (div_nonneg (mul_nonneg h1 (hrel0 i l)) (by positivity)) (hpF0 i l)
  have hbase0 : ∀ e : Fin N, 0 ≤ C1 * Lg * x.s2 / mxe_U x u e j ^ 2 * mxe_pF x u i l := fun e =>
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hC1 hLg0) hs20) (sq_nonneg _)) (hpF0 i l)
  have hbase : ∀ e, |mxe_D G x u e j Fv| ≤ C1 * Lg * x.s2 / mxe_U x u e j ^ 2 * mxe_pF x u i l := by
    intro e
    rw [← Real.norm_eq_abs, ← mxe_Good.force_norm x u i l]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (h.D_base u e j) (norm_nonneg _))
  have hvv : ‖x.vr u i j - x.vr u l j‖ ≤ mxe_rel x u i l := by
    have e : x.vr u i j - x.vr u l j = (x.D.γ u i).2 - (x.D.γ u l).2 := by
      unfold mx_Par.vr; abel
    rw [e]
    exact le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hH.le)
  have hvel : ∀ (y : Pos) (e e' : Fin N), ‖x.vr u e' j - x.vr u e j‖ ≤ mxe_rel x u i l → mxe_rel x u i l < mxe_U x u e j / 100 →
      |(fderiv ℝ (fun w => G x.vs W Wr x.hh x.A0 x.bb x.D.ε x.s2 y w) (x.vr u e j) Fv) -
        fderiv ℝ (fun w => G x.vs W Wr x.hh x.A0 x.bb x.D.ε x.s2 y w) (x.vr u e' j) Fv| ≤
        8 * C5 * Lg * x.s2 * mxe_rel x u i l / mxe_U x u e j ^ 3 * mxe_pF x u i l := by
    intro y e e' h1 h2
    have h := h.D_vel u y e j (x.vr u e' j) (h1.trans h2.le)
    rw [norm_sub_rev (x.vr u e j)] at h
    rw [← mxe_sub_apply, ← Real.norm_eq_abs, ← mxe_Good.force_norm x u i l]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine h.trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ?_) (pow_nonneg (hU0 e j).le 3)
    exact mul_nonneg (mul_nonneg (by positivity) hLg0) hs20
  have hsplit := mxe_split (a := mxe_D G x u i j Fv) (b := mxe_D G x u l j Fv)
    (m1 := fderiv ℝ (fun w => G x.vs W Wr x.hh x.A0 x.bb x.D.ε x.s2 (x.xr u l j) w) (x.vr u i j) Fv)
    (m2 := fderiv ℝ (fun w => G x.vs W Wr x.hh x.A0 x.bb x.D.ε x.s2 (x.xr u i j) w) (x.vr u l j) Fv)
    (act := mxe_act x u i j) (act' := mxe_act x u l j) (near := mxe_rel x u i l < mxe_U x u i j / 100) (near' := mxe_rel x u i l < mxe_U x u l j / 100)
    (base := C1 * Lg * x.s2 / mxe_U x u i j ^ 2 * mxe_pF x u i l) (base' := C1 * Lg * x.s2 / mxe_U x u l j ^ 2 * mxe_pF x u i l)
    (sp := mxe_S0 x M C2 u i j) (sp' := mxe_S0 x M C2 u l j)
    (vel := 8 * C5 * Lg * x.s2 * mxe_rel x u i l / mxe_U x u i j ^ 3 * mxe_pF x u i l)
    (vel' := 8 * C5 * Lg * x.s2 * mxe_rel x u i l / mxe_U x u l j ^ 3 * mxe_pF x u i l)
    (fun h' => by rw [h.D_zero u i j h']; rfl) (fun h' => by rw [h.D_zero u l j h']; rfl)
    (fun _ => hbase i) (fun _ => hbase l)
    (fun ha hn => ⟨h.spatial u i l j hτ ha, hvel (x.xr u l j) i l (by rw [norm_sub_rev]; exact hvv) hn⟩)
    (fun ha hn => by
      refine ⟨?_, by rw [abs_sub_comm]; exact hvel (x.xr u i j) l i hvv hn⟩
      have h := h.spatial u l i j hτ ha
      have hF' : mxe_Fv x u l i = -Fv := mxe_Good.force_neg x u i l
      rw [hF', map_neg, map_neg] at h
      have e : -(fderiv ℝ (fun w => G x.vs W Wr x.hh x.A0 x.bb x.D.ε x.s2 (x.xr u i j) w) (x.vr u l j) Fv -
          mxe_D G x u l j Fv) = -(-(mxe_D G x u l j Fv) -
          -(fderiv ℝ (fun w => G x.vs W Wr x.hh x.A0 x.bb x.D.ε x.s2 (x.xr u i j) w) (x.vr u l j) Fv)) := by
        ring
      rw [e]; exact h)
    (hbase0 i) (hbase0 l) (hS0 i j) (hS0 l j) (hvel0 i) (hvel0 l)
  refine hsplit.trans (add_le_add ?_ ?_)
  all_goals
    refine (le_of_eq rfl).trans ?_
  · by_cases ha : mxe_act x u i j
    swap
    · rw [if_neg ha, if_neg ha]
    rw [if_pos ha, if_pos ha]
    have hK := hKi ha
    have hQe : mxe_Q x Cq R0 u i l = Cq * Lg * (x.s2 / Wr) * (mxe_pF x u i l * min (mxe_rel x u i l) (mxe_Kp x u i l) / mxe_Kp x u i l ^ 2) := by
      simp only [mxe_Q, if_pos hK.2, ← hLgdef, ← hWrdef]
    have hKK := mxe_K hWr (hUW i j) hC01 (hKp i l) hK.1 (hrel0 i l)
    have hZ : 0 ≤ Lg * x.s2 * mxe_pF x u i l := mul_nonneg (mul_nonneg hLg0 hs20) (hpF0 i l)
    have hm0 : 0 ≤ min (mxe_rel x u i l) (mxe_Kp x u i l) / mxe_Kp x u i l ^ 2 :=
      div_nonneg (le_min (hrel0 i l) (hWr.le.trans (hKp i l))) (sq_nonneg _)
    have eQ : mxe_Q x Cq R0 u i l = (Lg * x.s2 * mxe_pF x u i l) * ((C1 + 8 * C5) *
        (100 * C0 ^ 2 / Wr * (min (mxe_rel x u i l) (mxe_Kp x u i l) / mxe_Kp x u i l ^ 2))) := by
      rw [hQe, hCqdef]; ring
    have hX0 : 0 ≤ 100 * C0 ^ 2 / Wr * (min (mxe_rel x u i l) (mxe_Kp x u i l) / mxe_Kp x u i l ^ 2) :=
      mul_nonneg (div_nonneg (by positivity) hWr.le) hm0
    split_ifs with hn hc hc
    · have hv : 8 * C5 * Lg * x.s2 * mxe_rel x u i l / mxe_U x u i j ^ 3 * mxe_pF x u i l ≤ mxe_Q x Cq R0 u i l := by
        have e1 : 8 * C5 * Lg * x.s2 * mxe_rel x u i l / mxe_U x u i j ^ 3 * mxe_pF x u i l =
            (Lg * x.s2 * mxe_pF x u i l) * ((8 * C5) * (mxe_rel x u i l / mxe_U x u i j ^ 3)) := by ring
        rw [e1, eQ]
        refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (hKK.2 hn) ?_ (by positivity)) hZ
        exact div_nonneg (hrel0 i l) (pow_nonneg (hU0 i j).le 3)
      linarith
    · exact absurd (by linarith [hU0 i j] : mxe_rel x u i l ≤ mxe_U x u i j) hc
    all_goals
      have hb : C1 * Lg * x.s2 / mxe_U x u i j ^ 2 * mxe_pF x u i l ≤ mxe_Q x Cq R0 u i l := by
        have e1 : C1 * Lg * x.s2 / mxe_U x u i j ^ 2 * mxe_pF x u i l =
            (Lg * x.s2 * mxe_pF x u i l) * (C1 * (1 / mxe_U x u i j ^ 2)) := by ring
        rw [e1, eQ]
        refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (hKK.1 (not_lt.1 hn)) ?_ (by positivity)) hZ
        positivity
      linarith [hS0 i j]
  · by_cases ha : mxe_act x u l j
    swap
    · rw [if_neg ha, if_neg ha]
    rw [if_pos ha, if_pos ha]
    have hK := hKl ha
    have hQe : mxe_Q x Cq R0 u l i = Cq * Lg * (x.s2 / Wr) * (mxe_pF x u i l * min (mxe_rel x u i l) (mxe_Kp x u i l) / mxe_Kp x u i l ^ 2) := by
      rw [mxe_Good.Q_symm x Cq R0 u l i]; simp only [mxe_Q, if_pos hK.2, ← hLgdef, ← hWrdef]
    have hKK := mxe_K hWr (hUW l j) hC01 (hKp i l) hK.1 (hrel0 i l)
    have hZ : 0 ≤ Lg * x.s2 * mxe_pF x u i l := mul_nonneg (mul_nonneg hLg0 hs20) (hpF0 i l)
    have hm0 : 0 ≤ min (mxe_rel x u i l) (mxe_Kp x u i l) / mxe_Kp x u i l ^ 2 :=
      div_nonneg (le_min (hrel0 i l) (hWr.le.trans (hKp i l))) (sq_nonneg _)
    have eQ : mxe_Q x Cq R0 u l i = (Lg * x.s2 * mxe_pF x u i l) * ((C1 + 8 * C5) *
        (100 * C0 ^ 2 / Wr * (min (mxe_rel x u i l) (mxe_Kp x u i l) / mxe_Kp x u i l ^ 2))) := by
      rw [hQe, hCqdef]; ring
    have hX0 : 0 ≤ 100 * C0 ^ 2 / Wr * (min (mxe_rel x u i l) (mxe_Kp x u i l) / mxe_Kp x u i l ^ 2) :=
      mul_nonneg (div_nonneg (by positivity) hWr.le) hm0
    rw [hrels l i]
    split_ifs with hn hc hc
    · have hv : 8 * C5 * Lg * x.s2 * mxe_rel x u i l / mxe_U x u l j ^ 3 * mxe_pF x u i l ≤ mxe_Q x Cq R0 u l i := by
        have e1 : 8 * C5 * Lg * x.s2 * mxe_rel x u i l / mxe_U x u l j ^ 3 * mxe_pF x u i l =
            (Lg * x.s2 * mxe_pF x u i l) * ((8 * C5) * (mxe_rel x u i l / mxe_U x u l j ^ 3)) := by ring
        rw [e1, eQ]
        refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (hKK.2 hn) ?_ (by positivity)) hZ
        exact div_nonneg (hrel0 i l) (pow_nonneg (hU0 l j).le 3)
      linarith
    · exact absurd (by linarith [hU0 l j] : mxe_rel x u i l ≤ mxe_U x u l j) hc
    all_goals
      have hb : C1 * Lg * x.s2 / mxe_U x u l j ^ 2 * mxe_pF x u i l ≤ mxe_Q x Cq R0 u l i := by
        have e1 : C1 * Lg * x.s2 / mxe_U x u l j ^ 2 * mxe_pF x u i l =
            (Lg * x.s2 * mxe_pF x u i l) * (C1 * (1 / mxe_U x u l j ^ 2)) := by ring
        rw [e1, eQ]
        refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (hKK.1 (not_lt.1 hn)) ?_ (by positivity)) hZ
        positivity
      linarith [hS0 l j]

end mxe_Good

end ChaosF.Proofs
