module

public import ChaosF.Section3.Proofs.MxAddB4P

/-! # Part F, Section 3: `mixed_impulse`, internal forces in the additional test, the bound at one time (FILE MxAddB5, prefix `mxe_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical

variable {N : ℕ}

/-- The sparse integrand of one application, cut at the level `R0`. -/
noncomputable def mxe_Sp (x : mx_Par N) (R0 : ℝ) (u : ℝ) : ℝ :=
  ∑ e ∈ x.A, ∑ f ∈ x.A.filter (fun f => e < f ∧
      Sparse.pairLevel x.D.par x.A (x.H.entry x.D) x.D.γ u e f ≤ R0),
    Sparse.pairF x.D.ζ x.D.par.ε (x.D.γ u) e f *
      min (Sparse.relSize x.D.par.H (x.D.γ u e) (x.D.γ u f))
        (Sparse.pairLevel x.D.par x.A (x.H.entry x.D) x.D.γ u e f) /
      Sparse.pairLevel x.D.par x.A (x.H.entry x.D) x.D.γ u e f ^ 2

/-- The constant of the bound at one time. -/
noncomputable def mxe_K1 (C1 C5 C2 C0 n1 : ℝ) : ℝ := 16 * C2 * C0 * (n1 + 1) + 2 * (100 * C0 ^ 2 * (C1 + 8 * C5)) * n1

/-- The gain `c0` of the crowding number against `U²`. -/
noncomputable def mxe_c0 : ℝ := -(3 * (6 * eta) + 100315 * eta / 2 + (739 / 1000 - 1) - 2 * eW)

namespace mxe_Good

variable {G : mxe_Fun} {M : ℕ} {x : mx_Par N} {C1 C5 C2 : ℝ}

set_option maxHeartbeats 700000 in
lemma point (h : mxe_Good G M x C1 C5 C2) (hk : ContDiff ℝ (⊤ : ℕ∞) (mxe_k G x)) (hN2 : 2 ≤ N) (u : ℝ)
    (hu : u ∈ Ioo 0 x.t) (C0 Cs : ℝ) (hC01 : 1 ≤ C0) (hCs : 0 < Cs) (ps po : ℕ)
    (hβ : BetaRange x.D.β) (hpk : x.D.par.p ≤ x.D.k) (hcardA : (x.A.card : ℝ) ≤ x.D.k)
    (hbox : ∀ e, ‖x.D.γ u e‖ ≤ (N : ℝ) ^ (3 : ℕ))
    (hsum : ∀ q : Phase, ‖q‖ ≤ (N : ℝ) ^ 6 →
      ∑ j ∈ x.J, (if ‖q.1 - x.X j u‖ ≤ 2 * x.pwv (q.2 - x.V j u) ∧ ‖q.2 - x.V j u‖ ≤ (N : ℝ) ^ 4 then x.Gam M (q.2 - x.V j u) else 0)
        ≤ Cs * logScale N ^ ps)
    (hocc : ∀ e ∈ x.B u, ∀ j ∈ x.J, u < x.tau j →
      ∀ U : ℝ, sc eWr N ≤ U → U ≤ 8 * sc eW N → ‖x.vr u e j‖ ≤ U → ‖x.xr u e j‖ ≤ sc eH N * U →
        Sparse.level x.D.par x.A (x.H.entry x.D) x.D.γ u (Sparse.mark x.D.par.H 0 u (x.D.γ u e)) ≤ C0 * U ∧
        ((x.A.filter fun f => Sparse.relSize x.D.par.H (x.D.γ u e) (x.D.γ u f) ≤ U).card : ℝ) ≤
          C0 * logScale N ^ po * x.D.par.crowd N U)
    (h2W : (2 : ℝ) ≤ sc (6 * eta) N) (hRN : 2 * C0 ≤ sc (3 * (6 * eta) / 4) N)
    (hhhH : 8 * x.hh ≤ sc eH N * sc eWr N) :
    -(x.pairDiff (mxe_fam G x) u) ≤
      mxe_K1 C1 C5 C2 C0 ((6 : ℝ) ^ M * Cs) * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * logScale N ^ (po + ps) *
          sc (-mxe_c0) N * (x.Sm (x.qs M) u + x.Sm (x.qe M) u) +
        mxe_K1 C1 C5 C2 C0 ((6 : ℝ) ^ M * Cs) * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * logScale N ^ (po + ps) *
          sc (-mxe_c0) N * (x.D.k * x.s2 / x.hh) +
        mxe_K1 C1 C5 C2 C0 ((6 : ℝ) ^ M * Cs) * (1 + Real.log (1 + 8 * x.hh / x.D.ε)) * logScale N ^ (po + ps) *
          (x.s2 / sc eWr N) * mxe_Sp x (logScale N ^ 0 * x.D.par.Rflat N) u := by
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
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hvsW := h.hvsW
  have hpw4 : ∀ v : Pos, x.pwv v ≤ 4 * x.hh := fun v => mx_pw_le_hh h.hhp h.hA0 h.hbp (mx_sc_pos _ N (lt_of_lt_of_le one_pos h.hN)) v
  have huI : u ∈ Ico 0 x.t := ⟨hu.1.le, hu.2⟩
  have huc : u ∈ Icc 0 x.t := ⟨hu.1.le, hu.2.le⟩
  have hL1 : 1 ≤ logScale N := vc_L_ge_one hN2
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  have hD_beta := hβ
  have hC00 : 0 ≤ C0 := zero_le_one.trans hC01
  set Cq : ℝ := 100 * C0 ^ 2 * (C1 + 8 * C5) with hCqdef
  have hCq0 : 0 ≤ Cq := by rw [hCqdef]; positivity
  set n1 : ℝ := (6 : ℝ) ^ M * Cs with hn1
  have hn10 : 0 ≤ n1 := by rw [hn1]; positivity
  set K1 : ℝ := mxe_K1 C1 C5 C2 C0 n1 with hK1d
  have hK1def : K1 = 16 * C2 * C0 * (n1 + 1) + 2 * Cq * n1 := rfl
  have hK10 : 0 ≤ K1 := by rw [hK1def]; positivity
  set c0 : ℝ := mxe_c0 with hc0d
  have hc0def : c0 = -(3 * (6 * eta) + 100315 * eta / 2 + (739 / 1000 - 1) - 2 * eW) := rfl
  set R0 : ℝ := logScale N ^ 0 * x.D.par.Rflat N with hR0def
  have hp : 0 < x.D.par.p := Real.rpow_pos_of_pos hNpos _
  have hk0 : 0 < x.D.k := hp.trans_le hpk
  have hBA : x.B u ⊆ x.A := Finset.filter_subset _ _
  have hBk : ((x.B u).card : ℝ) ≤ x.D.k := le_trans (by exact_mod_cast Finset.card_le_card hBA) hcardA
  set J' := x.J.filter (fun j => u < x.tau j) with hJ'
  set P : ℝ := logScale N ^ (po + ps) with hPdef
  have hP1 : 1 ≤ P := one_le_pow₀ hL1
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  set A1 : ℝ := K1 * Lg * P with hA1def
  -- facts at an active point of an unmarked source
  have hfacts : ∀ e ∈ x.B u, ∀ j ∈ J', mxe_act x u e j →
      mxe_U x u e j ≤ 2 * W ∧
      Sparse.level x.D.par x.A (x.H.entry x.D) x.D.γ u (Sparse.mark x.D.par.H 0 u (x.D.γ u e)) ≤ C0 * mxe_U x u e j ∧
      ((x.A.filter fun f => mxe_rel x u e f ≤ mxe_U x u e j).card : ℝ) ≤ C0 * logScale N ^ po * x.D.par.crowd N (mxe_U x u e j) := by
    intro e he j hj hac
    rw [hJ', Finset.mem_filter] at hj
    have hU2 : mxe_U x u e j ≤ 2 * W := max_le (by linarith) hac.2
    have hx1 : ‖x.xr u e j‖ ≤ H * mxe_U x u e j := by
      calc ‖x.xr u e j‖ ≤ 2 * x.pwv (x.vr u e j) := hac.1
        _ ≤ 8 * x.hh := by linarith [hpw4 (x.vr u e j)]
        _ ≤ H * Wr := hhhH
        _ ≤ H * mxe_U x u e j := mul_le_mul_of_nonneg_left (hUW e j) hH.le
    have h := hocc e he j hj.1 hj.2 (mxe_U x u e j) (hUW e j) (hU2.trans (by linarith))
      (le_max_right _ _) hx1
    exact ⟨hU2, h.1, h.2⟩
  have hR1 : ∀ V : ℝ, V ≤ 2 * W → V ≤ x.D.par.R1 N := by
    intro V hV
    exact hV.trans (mul_le_mul_of_nonneg_right h2W hW.le)
  have hRflat : 2 * C0 * W ≤ R0 := by
    have h1 := hRN
    have e : x.D.par.Rflat N = sc (3 * (6 * eta) / 4) N * W := by
      show sc (-(6 * eta) / 4) N * (sc (6 * eta) N * W) = _
      rw [← mul_assoc, mx_sc_add _ _ N hNpos]
      congr 2
      ring
    rw [hR0def, pow_zero, one_mul, e]
    exact mul_le_mul_of_nonneg_right h1 hW.le
  have hKle : ∀ e ∈ x.B u, ∀ f, ∀ j ∈ J', mxe_act x u e j → mxe_Kp x u e f ≤ C0 * mxe_U x u e j ∧ mxe_Kp x u e f ≤ R0 := by
    intro e he f j hj hac
    have h := hfacts e he j hj hac
    have h1 : mxe_Kp x u e f ≤ C0 * mxe_U x u e j := (min_le_left _ _).trans h.2.1
    refine ⟨h1, h1.trans (le_trans ?_ hRflat)⟩
    calc C0 * mxe_U x u e j ≤ C0 * (2 * W) := mul_le_mul_of_nonneg_left h.1 hC00
      _ = 2 * C0 * W := by ring
  have hpair : ∀ i ∈ x.B u, ∀ l ∈ x.B u, ∀ j ∈ J',
      -(mxe_D G x u i j (mxe_Fv x u i l) - mxe_D G x u l j (mxe_Fv x u i l)) ≤
        (if mxe_act x u i j then (if mxe_rel x u i l ≤ mxe_U x u i j then mxe_S0 x M C2 u i j else 0) +
            mxe_Q x Cq R0 u i l else 0) +
          (if mxe_act x u l j then (if mxe_rel x u l i ≤ mxe_U x u l j then mxe_S0 x M C2 u l j else 0) +
            mxe_Q x Cq R0 u l i else 0) := by
    intro i hi l hl j hj
    refine h.pair u i l j (Finset.mem_filter.1 hj).2 C0 Cq R0 hC01 hCqdef
      (fun ha => hKle i hi l j hj ha) (fun ha => ?_)
    rw [mxe_Good.Kp_symm x u i l]
    exact hKle l hl i j hj ha
  -- counts of the sources
  have hcount : ∀ e ∈ x.B u, ∑ j ∈ J', (if mxe_act x u e j then x.Gam M (x.vr u e j) else 0) ≤ Cs * logScale N ^ ps ∧
      ((J'.filter fun j => mxe_act x u e j).card : ℝ) ≤ n1 * logScale N ^ ps := by
    intro e he
    have hq : ‖x.D.γ u e‖ ≤ (N : ℝ) ^ 6 := (hbox e).trans (pow_le_pow_right₀ hN1 (by norm_num))
    have h := hsum (x.D.γ u e) hq
    have h1 : ∑ j ∈ J', (if mxe_act x u e j then x.Gam M (x.vr u e j) else 0) ≤ Cs * logScale N ^ ps := by
      refine le_trans ?_ h
      refine le_trans (Finset.sum_le_sum fun j _ => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun j => u < x.tau j) x.J)
          (fun j _ _ => ?_))
      · by_cases ha : mxe_act x u e j
        · have h4 : ‖x.vr u e j‖ ≤ (N : ℝ) ^ 4 := by
            have : (2 : ℝ) ≤ (N : ℝ) ^ 4 := hN'.trans (le_self_pow₀ hN1 (by norm_num))
            linarith [ha.2]
          have hcond : ‖(x.D.γ u e).1 - x.X j u‖ ≤ 2 * x.pwv ((x.D.γ u e).2 - x.V j u) ∧
              ‖(x.D.γ u e).2 - x.V j u‖ ≤ (N : ℝ) ^ 4 := ⟨ha.1, h4⟩
          rw [if_pos ha, if_pos hcond]
          exact le_rfl
        · rw [if_neg ha]
          split_ifs
          · exact (hGam0 _).le
          · exact le_rfl
      · split_ifs
        · exact (hGam0 _).le
        · exact le_rfl
    refine ⟨h1, ?_⟩
    have h6 : (0 : ℝ) < (6 : ℝ) ^ M := by positivity
    have h2 : ((6 : ℝ) ^ M)⁻¹ * ((J'.filter fun j => mxe_act x u e j).card : ℝ) ≤
        ∑ j ∈ J', (if mxe_act x u e j then x.Gam M (x.vr u e j) else 0) := by
      rw [← Finset.sum_filter, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj => ?_
      exact mxe_Gam_ge x.vs W M _ hW.le hvs hvsW (Finset.mem_filter.1 hj).2.2
    have h3' := h2.trans h1
    rw [inv_mul_le_iff₀ h6] at h3'
    rw [hn1, mul_assoc]; exact h3'
  have hcardS : ∀ e ∈ x.B u, ∀ j ∈ J', mxe_act x u e j →
      (((x.B u).filter fun f => mxe_rel x u e f ≤ mxe_U x u e j).card : ℝ) * mxe_S0 x M C2 u e j ≤
        16 * C2 * C0 * Lg * logScale N ^ po * sc (-c0) N * (mxe_Y x M u e j + x.s2 / x.hh * x.Gam M (x.vr u e j)) := by
    intro e he j hj ha
    have h := hfacts e he j hj ha
    have hc1 : (((x.B u).filter fun f => mxe_rel x u e f ≤ mxe_U x u e j).card : ℝ) ≤
        C0 * logScale N ^ po * x.D.par.crowd N (mxe_U x u e j) :=
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hBA))) h.2.2
    have hcr' := mxe_crowd x.D.par N hNpos hp hpk hW hWr (hUW e j) (hR1 _ h.1)
    have hsc : x.s2 * (x.D.par.crowd N (mxe_U x u e j) / mxe_U x u e j ^ 2) ≤ sc (-c0) N := by
      refine (mul_le_mul_of_nonneg_left hcr' hs20).trans ?_
      have hs2le : x.s2 ≤ sc (739 / 1000 - 1) N := by
        have e1 : x.s2 = (N : ℝ) ^ (x.D.β - 1) := by
          rw [hs2]
          have e2 : x.D.ε = (N : ℝ) ^ (-x.D.β) := rfl
          unfold charge
          rw [e2, Real.rpow_neg hNpos.le, Real.rpow_sub hNpos, Real.rpow_one]
          field_simp
        rw [e1]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hβ.2])
      have e3 : (N : ℝ) ^ (3 * x.D.par.ν) = sc (3 * (6 * eta)) N := rfl
      have e4 : Real.sqrt x.D.par.p = sc (100315 * eta / 2) N := by
        show Real.sqrt ((N : ℝ) ^ (100315 * eta)) = (N : ℝ) ^ (100315 * eta / 2)
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
        congr 1
        ring
      have e5 : x.D.par.W ^ 2 = sc (2 * eW) N := by
        show (sc eW N) ^ 2 = sc (2 * eW) N
        rw [sq, mx_sc_add _ _ N hNpos, two_mul]
      rw [e3, e4, e5, mx_sc_add _ _ N hNpos, ← mx_sc_sub _ _ N hNpos]
      refine (mul_le_mul_of_nonneg_right hs2le (mx_sc_nonneg _ N)).trans (le_of_eq ?_)
      rw [mx_sc_add _ _ N hNpos]
      congr 1
      rw [hc0def]; ring
    have hZ0 : 0 ≤ mxe_Y x M u e j + x.s2 / x.hh * x.Gam M (x.vr u e j) :=
      add_nonneg (hY0 e j) (mul_nonneg (div_nonneg hs20 hhp'.le) (hGam0 _).le)
    refine (mul_le_mul_of_nonneg_right hc1 (hS0 e j)).trans ?_
    have e6 : C0 * logScale N ^ po * x.D.par.crowd N (mxe_U x u e j) * mxe_S0 x M C2 u e j =
        16 * C2 * C0 * Lg * logScale N ^ po * (x.s2 * (x.D.par.crowd N (mxe_U x u e j) / mxe_U x u e j ^ 2)) *
          (mxe_Y x M u e j + x.s2 / x.hh * x.Gam M (x.vr u e j)) := by
      simp only [mxe_S0, ← hLgdef]; ring
    rw [e6]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsc ?_) hZ0
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC00) hLg0) (pow_nonneg hL0 _)
  -- summation
  have hbig := mxe_sum_bound x.A (x.B u) x.J J' (hBA) (Finset.filter_subset _ _)
    (fun i l j => -(mxe_D G x u i j (mxe_Fv x u i l) - mxe_D G x u l j (mxe_Fv x u i l)))
    (mxe_act x u) (fun e f j => mxe_rel x u e f ≤ mxe_U x u e j) (mxe_S0 x M C2 u) (mxe_Q x Cq R0 u) (mxe_Y x M u)
    (fun e j => x.Gam M (x.vr u e j))
    (16 * C2 * C0 * Lg * logScale N ^ po * sc (-c0) N) (n1 * logScale N ^ ps) (x.s2 / x.hh)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC00) hLg0) (pow_nonneg hL0 _))
      (mx_sc_nonneg _ N))
    (div_nonneg hs20 hhp'.le) (mul_nonneg hn10 (pow_nonneg hL0 _)) hS0 (h.Q_nonneg hCq0 R0 u) (mxe_Good.Q_symm x Cq R0 u) (mxe_Good.Q_diag x Cq R0 u) hY0 hpair hcardS
    (fun e he => (hcount e he).2)
    (fun e he => (hcount e he).1.trans (mul_le_mul_of_nonneg_right (by
      rw [hn1]
      exact le_mul_of_one_le_left hCs.le (one_le_pow₀ (by norm_num))) (pow_nonneg hL0 _)))
  have hneg : -(x.pairDiff (mxe_fam G x) u) = ∑ i ∈ x.B u, ∑ l ∈ (x.B u).filter (fun l => i < l),
      ∑ j ∈ J', -(mxe_D G x u i j (mxe_Fv x u i l) - mxe_D G x u l j (mxe_Fv x u i l)) := by
    rw [mxe_pairDiff_eq G x hk u]
    simp only [← Finset.sum_neg_distrib]
    rfl
  rw [hneg]
  refine hbig.trans ?_
  have hQS : (∑ e ∈ x.A, ∑ f ∈ x.A, if e < f then mxe_Q x Cq R0 u e f else 0) = Cq * Lg * (x.s2 / Wr) * mxe_Sp x R0 u := by
    simp only [mxe_Sp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h1 : e < f
    · by_cases h2 : mxe_Kp x u e f ≤ R0
      · rw [if_pos h1, if_pos (show e < f ∧ Sparse.pairLevel x.D.par x.A (x.H.entry x.D) x.D.γ u e f ≤ R0 from ⟨h1, h2⟩)]
        simp only [mxe_Q, if_pos h2, ← hLgdef, ← hWrdef]
        rfl
      · rw [if_pos h1, if_neg (show ¬(e < f ∧ Sparse.pairLevel x.D.par x.A (x.H.entry x.D) x.D.γ u e f ≤ R0) from fun h => h2 h.2)]
        simp only [mxe_Q, if_neg h2]
    · rw [if_neg h1, if_neg (show ¬(e < f ∧ Sparse.pairLevel x.D.par x.A (x.H.entry x.D) x.D.γ u e f ≤ R0) from fun h => h1 h.1)]
  have hY : (∑ e ∈ x.B u, ∑ j ∈ x.J, mxe_Y x M u e j) = x.Sm (x.qs M) u + x.Sm (x.qe M) u := by
    simp only [mxe_Y, Finset.sum_add_distrib, mx_Par.Sm]
  rw [hQS, hY]
  have hSm0 : 0 ≤ x.Sm (x.qs M) u + x.Sm (x.qe M) u := by
    rw [← hY]; exact Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun j _ => hY0 e j
  have hSp0 : 0 ≤ mxe_Sp x R0 u := by
    simp only [mxe_Sp]
    refine Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ => ?_
    exact div_nonneg (mul_nonneg (hpF0 e f) (le_min (hrel0 e f) (hWr.le.trans (hKp e f)))) (sq_nonneg _)
  have hPpo : logScale N ^ po ≤ P := pow_le_pow_right₀ hL1 (Nat.le_add_right _ _)
  have hPps : logScale N ^ ps ≤ P := pow_le_pow_right₀ hL1 (Nat.le_add_left _ _)
  have hPP : logScale N ^ po * logScale N ^ ps = P := (pow_add _ _ _).symm
  have hks : 0 ≤ x.s2 / x.hh := div_nonneg hs20 hhp'.le
  have hc160 : 0 ≤ 16 * C2 * C0 := mul_nonneg (by positivity) hC00
  have hsc0 := mx_sc_nonneg (-c0) N
  have hT1 : 16 * C2 * C0 * Lg * logScale N ^ po * sc (-c0) N *
        (x.Sm (x.qs M) u + x.Sm (x.qe M) u + x.s2 / x.hh * ((x.B u).card * (n1 * logScale N ^ ps))) ≤
      (16 * C2 * C0 * (n1 + 1)) * Lg * P * sc (-c0) N *
        (x.Sm (x.qs M) u + x.Sm (x.qe M) u + x.D.k * x.s2 / x.hh) := by
    have hZ0 : 0 ≤ 16 * C2 * C0 * Lg * sc (-c0) N := mul_nonneg (mul_nonneg hc160 hLg0) hsc0
    have h1 : logScale N ^ po * (x.Sm (x.qs M) u + x.Sm (x.qe M) u +
          x.s2 / x.hh * ((x.B u).card * (n1 * logScale N ^ ps))) ≤
        (n1 + 1) * P * (x.Sm (x.qs M) u + x.Sm (x.qe M) u + x.D.k * x.s2 / x.hh) := by
      have h2 : logScale N ^ po * (x.Sm (x.qs M) u + x.Sm (x.qe M) u) ≤
          (n1 + 1) * P * (x.Sm (x.qs M) u + x.Sm (x.qe M) u) :=
        mul_le_mul_of_nonneg_right (hPpo.trans (le_mul_of_one_le_left hP0 (by linarith))) hSm0
      have h3 : logScale N ^ po * (x.s2 / x.hh * ((x.B u).card * (n1 * logScale N ^ ps))) ≤
          (n1 + 1) * P * (x.D.k * x.s2 / x.hh) := by
        have e : logScale N ^ po * (x.s2 / x.hh * ((x.B u).card * (n1 * logScale N ^ ps))) =
            n1 * P * (((x.B u).card : ℝ) * (x.s2 / x.hh)) := by rw [← hPP]; ring
        have e2 : x.D.k * x.s2 / x.hh = x.D.k * (x.s2 / x.hh) := by ring
        rw [e, e2]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hP0)
          (mul_le_mul_of_nonneg_right (hBk) hks) (mul_nonneg (Nat.cast_nonneg _) hks)
          (mul_nonneg (by linarith) hP0)
      rw [mul_add, mul_add ((n1 + 1) * P)]
      exact add_le_add h2 h3
    have := mul_le_mul_of_nonneg_left h1 hZ0
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  have hT2 : n1 * logScale N ^ ps * (2 * (Cq * Lg * (x.s2 / Wr) * mxe_Sp x R0 u)) ≤
      (2 * Cq * n1) * Lg * P * (x.s2 / Wr) * mxe_Sp x R0 u := by
    have h1 : 0 ≤ 2 * Cq * n1 * Lg * (x.s2 / Wr) * mxe_Sp x R0 u :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCq0) hn10) hLg0)
        (div_nonneg hs20 hWr.le)) hSp0
    have := mul_le_mul_of_nonneg_left hPps h1
    refine le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
  refine (add_le_add hT1 hT2).trans ?_
  have hKa : 16 * C2 * C0 * (n1 + 1) ≤ K1 := by
    rw [hK1def]; exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two hCq0) hn10)
  have hKb : 2 * Cq * n1 ≤ K1 := by
    rw [hK1def]; exact le_add_of_nonneg_left (mul_nonneg hc160 (by linarith))
  have hZ1 : 0 ≤ x.Sm (x.qs M) u + x.Sm (x.qe M) u + x.D.k * x.s2 / x.hh :=
    add_nonneg hSm0 (div_nonneg (mul_nonneg hk0.le hs20) hhp'.le)
  have hA1' : 16 * C2 * C0 * (n1 + 1) * Lg * P * sc (-c0) N ≤ A1 * sc (-c0) N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKa hLg0) hP0) hsc0
  have hA2' : 2 * Cq * n1 * Lg * P * (x.s2 / Wr) * mxe_Sp x R0 u ≤ A1 * (x.s2 / Wr) * mxe_Sp x R0 u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKb hLg0) hP0) (div_nonneg hs20 hWr.le)) hSp0
  refine (add_le_add (mul_le_mul_of_nonneg_right hA1' hZ1) hA2').trans (le_of_eq (by ring))

end mxe_Good

end ChaosF.Proofs
