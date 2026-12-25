module

public import ChaosF.Section3.Proofs.DpHelp
public import ChaosF.Section3.Proofs.DpCell
public import ChaosF.Section3.Proofs.DpTwo
public import ChaosF.Section3.Proofs.DpOk
public import ChaosF.Section3.Proofs.DpHit
public import ChaosF.Section3.Proofs.DpLocalA
public import ChaosF.Section3.Proofs.DpHyp
public import ChaosF.Section3.Proofs.RegSeparation
public import ChaosF.Section3.Proofs.RegRestart
public import ChaosF.Section3.Proofs.RegHyp
public import ChaosF.Section3.Proofs.MkFree

/-! # Part F, Section 3: few partners in a short window, `dp_short` (prefix `dps_`/`dp_`)

`dp_short`: for the partners `Pn` of a recipient `j` (`DpPartners` with `b' = sc eb N` and `M` as in `dp_pick`),
every window `[s, s + 4 D'']` contains at most `M/100` of them, where `D'' = H_s 2^lg/(2^(2lf) U³)`, `U = 2^lU sc eU N`.
The cells are of length `ℓ = min(D'', H_s min(1, 2^lf/2^lg))`, width `B = 8 · 2^lf · sc eb N` and speed `2U`;
the cell test of the recipient restarted at the beginning of a cell is hit by every partner in the cell
(`dph_hit` with the bounds of `rr_restart`, `rh_shift`, `rb_Hyp`, `rs_relvel_close`). The visits are the only sample
hypothesis (`VisitOK`). `dp_two`: the window bound gives two separated families (`dp_two_of_window`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

variable {N : ℕ}

set_option maxHeartbeats 600000 in
theorem dp_short (C c₂ : ℝ) (hC : 0 ≤ C) (hc₂ : 0 < c₂) (m : ℕ) (hm : 7 ≤ m) (K : ℝ) (hK3 : 3 ≤ K)
    (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad) (Kr CR : ℝ) (hKr : RegK T pad Cf cf Kr) (hCR : 0 < CR) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.Ready T pad Cf cf m₀ m₁ Kr CR f → ∀ H : Entries N, H.IsHistory D →
      ∀ (j : Fin N) (uj : ℝ), D.kind j ≠ Cls.secondary → j ∉ D.O → uj ∈ Icc 0 D.tf → uj ≤ H.entry D j →
      ∀ (lg lf lU : ℕ) (M : ℝ) (Pn : Finset (Fin N)) (τ : Fin N → ℝ),
      2 ^ lf * sc ed0 N ≤ sc (eD EStar) N → 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N →
      M = c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * (charge N / D.ε)) →
      DpPartners D H j uj lg lf lU (sc eb N) M Pn τ →
      VisitOK D.φ D.t₀ (D.γ 0) D.O m K C →
      ∀ s : ℝ, ((Pn.filter fun i => τ i ∈ Icc s (s + 4 * (sc eH N * 2 ^ lg /
        ((2 ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3)))).card : ℝ) ≤ M / 100 := by
  obtain ⟨Nh, hh⟩ := dp_hyp_setup T pad Cf cf m₀ m₁ Kr CR hKr hCR
  obtain ⟨Nr, hr⟩ := rr_restart T pad Cf cf
  obtain ⟨Np, hpadN⟩ := mk_pad pad hpadpos
  obtain ⟨N1, h1⟩ := dpo_pow_small (60 / 7) (ed0 + eH - eb) dpo_exp_1
  obtain ⟨N2, h2⟩ := dpo_pow_small 4 (EStar * eP + eb - eH - eU) dpo_exp_2
  obtain ⟨N3, h3⟩ := dpo_log_pow 4 16 (3 * (EStar * eP) + eb - eH) dpo_exp_3
  obtain ⟨N4, h4⟩ := dpo_pow_small (|Cf| + 100) (eH - eU) dpo_exp_4
  obtain ⟨N5, h5⟩ := dpo_log_pow 6 (1228800 * C / c₂) (739 / 1000 + 2 * eb + eH - ed0) dpo_exp_9
  obtain ⟨N6, h6⟩ := dpo_log_pow 6 (1600 * C / c₂) (739 / 1000 - 1 - ed0 - eU) dpo_exp_10
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨N7, h7⟩ := dpo_log_pow 2 4 (-(m : ℝ)) (by linarith)
  refine ⟨Nh + Nr + Np + N1 + N2 + N3 + N4 + N5 + N6 + N7 + 8, fun f N hN hN2 D hR H hH j uj hk hjO huj hje
    lg lf lU M Pn τ hU1 hU2 hM hP hV s => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have h1s : 60 / 7 * sc (ed0 + eH - eb) N ≤ 1 := h1 N (by omega)
  have h2s : 4 * sc (EStar * eP + eb - eH - eU) N ≤ 1 := h2 N (by omega)
  have h3s : 16 * logScale N ^ 4 * sc (3 * (EStar * eP) + eb - eH) N ≤ 1 := h3 N (by omega)
  have h4s : (|Cf| + 100) * sc (eH - eU) N ≤ 1 := h4 N (by omega)
  have h7s : 4 * logScale N ^ 2 * (N : ℝ) ^ (-(m : ℝ)) ≤ 1 := h7 N (by omega)
  have hrbD := hh f N (by omega) hN2 D hR H hH
  have hrbu : rb_Hyp D H uj := rb_Hyp_mono hrbD huj.2
  have hpad : D.tf < pad := lt_of_le_of_lt hR.physical.range.2 (hpadN N (by omega) hN2)
  have hD2tf : D.tf ≤ 2 * sc eH N := hR.physical.range.2
  have hPh := hR.physical
  have hC' := hR.data
  have hrr := hr f hC' N (by omega) D hPh hpad H hH uj hrbu huj.2 j hjO (hR.ref.speed j hjO).2 hje
  choose! zf hzf using hrr
  have hβ : D.β ≤ 739 / 1000 := hPh.beta.2
  have hLpos : 0 < logScale N := by linarith [ro_logScale_ge hN2]
  -- the constants of the cells
  obtain ⟨ℓ, hℓ⟩ : ∃ x : ℝ, x = min (sc eH N * 2 ^ lg / ((2 ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3))
      (sc eH N * min 1 ((2 : ℝ) ^ lf / (2 : ℝ) ^ lg)) := ⟨_, rfl⟩
  obtain ⟨Urel, hUrel⟩ : ∃ x : ℝ, x = 2 ^ lU * sc eU N := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x : ℝ, x = 8 * (2 : ℝ) ^ lf * sc eb N := ⟨_, rfl⟩
  obtain ⟨Ut, hUt⟩ : ∃ x : ℝ, x = 2 * Urel := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ x : ℝ, x = sc eH N * 2 ^ lg / ((2 ^ lf) ^ 2 * Urel ^ 3) := ⟨_, rfl⟩
  have hD2' : D2 = sc eH N * 2 ^ lg / ((2 ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3) := by rw [hD2, hUrel]
  rw [← hD2'] at hℓ
  have hHr : 0 < sc eH N := dps_sc_pos hN2 _
  have hBr : 0 < sc eb N := dps_sc_pos hN2 _
  have hUr : 0 < sc eU N := dps_sc_pos hN2 _
  have hp1 : (1 : ℝ) ≤ 2 ^ lg := one_le_pow₀ (by norm_num)
  have hq1 : (1 : ℝ) ≤ 2 ^ lf := one_le_pow₀ (by norm_num)
  have hw1 : (1 : ℝ) ≤ 2 ^ lU := one_le_pow₀ (by norm_num)
  have hp0 : (0 : ℝ) < 2 ^ lg := by positivity
  have hq0 : (0 : ℝ) < 2 ^ lf := by positivity
  have hsc0 : 0 ≤ sc ed0 N := (dps_sc_pos hN2 _).le
  have hUrelpos : 0 < Urel := by rw [hUrel]; exact mul_pos (by positivity) hUr
  have hUrelU : sc eU N ≤ Urel := by rw [hUrel]; exact le_mul_of_one_le_left hUr.le hw1
  have hD2pos : 0 < D2 := by
    rw [hD2]; exact div_pos (mul_pos hHr hp0) (mul_pos (pow_pos hq0 _) (pow_pos hUrelpos _))
  have hℓpos : 0 < ℓ := by
    rw [hℓ]; exact lt_min hD2pos (mul_pos hHr (lt_min one_pos (div_pos hq0 hp0)))
  have hℓH : ℓ ≤ sc eH N * min 1 ((2 : ℝ) ^ lf / (2 : ℝ) ^ lg) := by rw [hℓ]; exact min_le_right _ _
  have hℓH1 : ℓ ≤ sc eH N := hℓH.trans (mul_le_of_le_one_right hHr.le (min_le_left _ _))
  have hpℓ : (2 : ℝ) ^ lg * ℓ ≤ sc eH N * 2 ^ lf := by
    have h := mul_le_mul_of_nonneg_left hℓH hp0.le
    have e : (2 : ℝ) ^ lg * (sc eH N * min 1 ((2 : ℝ) ^ lf / (2 : ℝ) ^ lg)) ≤ sc eH N * 2 ^ lf := by
      have hm : (2 : ℝ) ^ lg * min 1 ((2 : ℝ) ^ lf / (2 : ℝ) ^ lg) ≤ 2 ^ lf := by
        have := min_le_right (1 : ℝ) ((2 : ℝ) ^ lf / (2 : ℝ) ^ lg)
        calc (2 : ℝ) ^ lg * min 1 ((2 : ℝ) ^ lf / (2 : ℝ) ^ lg) ≤ 2 ^ lg * ((2 : ℝ) ^ lf / (2 : ℝ) ^ lg) :=
              mul_le_mul_of_nonneg_left this hp0.le
          _ = 2 ^ lf := by field_simp
      nlinarith [hHr]
    linarith
  -- the exponent facts in product form
  have hE_eq : sc (eD EStar) N = sc ed0 N * sc (EStar * eP) N := dps_sc_add' hN1 ed0 (EStar * eP)
  have hqNe : (2 : ℝ) ^ lf ≤ sc (EStar * eP) N := by
    have h := hU1
    rw [hE_eq] at h
    exact le_of_mul_le_mul_left (by rw [mul_comm (sc ed0 N)]; exact h) (dps_sc_pos hN2 _)
  have hpNe : (2 : ℝ) ^ lg ≤ sc (EStar * eP) N := by
    have h := hU2
    rw [hE_eq] at h
    exact le_of_mul_le_mul_left (by rw [mul_comm (sc ed0 N)]; exact h) (dps_sc_pos hN2 _)
  have hd0E : sc ed0 N * sc (EStar * eP) N ≤ sc eH N := by
    rw [← dps_sc_add' hN1]; exact dps_sc_mono hN1 dps_exp_E
  have hH1 : 60 * sc eH N * sc ed0 N ≤ 7 * sc eb N := by
    have e : sc (ed0 + eH - eb) N * sc eb N = sc ed0 N * sc eH N := by
      rw [← dps_sc_add' hN1 (ed0 + eH - eb) eb, show ed0 + eH - eb + eb = ed0 + eH by ring, dps_sc_add' hN1]
    have h := mul_le_mul_of_nonneg_right h1s hBr.le
    nlinarith [h, e]
  have hCf : (|Cf| + 100) * sc eH N ≤ sc eU N := by
    have e : sc eH N = sc (eH - eU) N * sc eU N := by rw [← dps_sc_add' hN1]; congr 1; ring
    have h := mul_le_mul_of_nonneg_right h4s hUr.le
    rw [e]
    calc (|Cf| + 100) * (sc (eH - eU) N * sc eU N) = ((|Cf| + 100) * sc (eH - eU) N) * sc eU N := by ring
      _ ≤ 1 * sc eU N := h
      _ = sc eU N := one_mul _
  have hA2 : 4 * sc (EStar * eP) N * sc eb N ≤ sc eH N * sc eU N := by
    have e : sc (EStar * eP) N * sc eb N = sc (EStar * eP + eb - eH - eU) N * sc (eH + eU) N := by
      rw [← dps_sc_add' hN1, ← dps_sc_add' hN1]; congr 1; ring
    calc 4 * sc (EStar * eP) N * sc eb N = 4 * (sc (EStar * eP) N * sc eb N) := by ring
      _ = 4 * (sc (EStar * eP + eb - eH - eU) N * sc (eH + eU) N) := by rw [e]
      _ = (4 * sc (EStar * eP + eb - eH - eU) N) * sc (eH + eU) N := by ring
      _ ≤ 1 * sc (eH + eU) N := mul_le_mul_of_nonneg_right h2s (dps_sc_pos hN2 _).le
      _ = sc eH N * sc eU N := by rw [one_mul, dps_sc_add' hN1]
  have hA3 : 16 * logScale N ^ 4 * sc (EStar * eP) N ^ 3 * sc eb N ≤ sc eH N := by
    have c3 : sc (EStar * eP) N ^ 3 = sc (3 * (EStar * eP)) N := by
      rw [show 3 * (EStar * eP) = EStar * eP + EStar * eP + EStar * eP by ring, dps_sc_add' hN1,
        dps_sc_add' hN1]; ring
    have e3 : sc (EStar * eP) N ^ 3 * sc eb N = sc (3 * (EStar * eP) + eb - eH) N * sc eH N := by
      rw [c3, ← dps_sc_add' hN1 (3 * (EStar * eP)) eb, ← dps_sc_add' hN1 (3 * (EStar * eP) + eb - eH) eH]
      congr 1; ring
    calc 16 * logScale N ^ 4 * sc (EStar * eP) N ^ 3 * sc eb N
        = 16 * logScale N ^ 4 * (sc (EStar * eP) N ^ 3 * sc eb N) := by ring
      _ = (16 * logScale N ^ 4 * sc (3 * (EStar * eP) + eb - eH) N) * sc eH N := by rw [e3]; ring
      _ ≤ 1 * sc eH N := mul_le_mul_of_nonneg_right h3s hHr.le
      _ = sc eH N := one_mul _
  -- the set-up of the cells
  have hM' : M = c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * sc (D.β - 1) N) := by
    rw [hM, dps_s2 D hN1]
  have hOout : ∀ i ∈ Pn, i ∉ D.O := fun i hi hO =>
    (hP.disp i hi).1.2.1 (by unfold Entries.cur; exact Finset.mem_union_left _ hO)
  obtain ⟨tests, htests⟩ : ∃ t : ℕ → VisitTest, ∀ k, t k =
      dphTest D.φ D.t₀ (zf ((k : ℝ) * ℓ)) ((k : ℝ) * ℓ) ℓ B Ut := ⟨_, fun k => rfl⟩
  have hlen : ∀ k, (tests k).len = ℓ := fun k => by rw [htests]; rfl
  have hBt : ∀ k, (tests k).B = B := fun k => by rw [htests]; rfl
  have hUtt : ∀ k, (tests k).U = Ut := fun k => by rw [htests]; rfl
  have hS : ∀ i ∈ Pn.filter (fun i => τ i ∈ Icc s (s + 4 * D2)), i ∉ D.O ∧
      τ i ∈ Icc s (s + 4 * D2) ∧ τ i ∈ Icc 0 (2 * sc eH N) := by
    intro i hi
    obtain ⟨hiP, hτs⟩ := Finset.mem_filter.1 hi
    exact ⟨hOout i hiP, hτs, (hP.time i hiP).1, (hP.time i hiP).2.trans (huj.2.trans hD2tf)⟩
  have hT : ∀ i ∈ Pn.filter (fun i => τ i ∈ Icc s (s + 4 * D2)), ∀ k : ℕ, (k : ℝ) * ℓ ≤ τ i →
      τ i ≤ (k : ℝ) * ℓ + ℓ → (tests k).Ok D.φ D.t₀ N m ∧ ∃ u, (tests k).Hit D.φ D.t₀ K u (D.γ 0 i) := by
    intro i hi k hk1 hk2
    obtain ⟨hiP, _⟩ := Finset.mem_filter.1 hi
    have hdisp := hP.disp i hiP
    have hτt := hP.time i hiP
    have hsp := hP.speed i hiP
    have hlev := hP.level i hiP
    have hcl := hP.close i hiP
    have hiO := hOout i hiP
    have hst0 : 0 ≤ (k : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg k) hℓpos.le
    have hstuj : (k : ℝ) * ℓ ∈ Icc 0 uj := ⟨hst0, hk1.trans hτt.2⟩
    have hzk := hzf _ hstuj
    have hu0 : 0 ≤ τ i := hτt.1
    have hτuj : τ i ∈ Icc 0 uj := hτt
    have hτ2 : τ i ≤ 2 * sc eH N := hτt.2.trans (huj.2.trans hD2tf)
    have hUL : Urel ≤ 2 * logScale N ^ 2 := by
      have h1 := norm_sub_le (D.γ 0 i).2 (D.γ 0 j).2
      have h2 := (hR.ref.speed i hiO).1
      have h3 := (hR.ref.speed j hjO).1
      linarith [hsp.1]
    have hmesh : B / Ut ≤ ℓ :=
      dps_mesh_abs (2 ^ lg) (2 ^ lf) Urel (sc eH N) (sc eb N) (logScale N) D2 ℓ B Ut (sc eU N)
        (sc (EStar * eP) N) hp1 hq1 hqNe hpNe hHr hUrelpos hBr hUrelU (by rw [hD2]) hℓ hB hUt hA2 hA3 hUL
    have hzn : ‖zf ((k : ℝ) * ℓ)‖ ≤ (N : ℝ) ^ m := by
      have h7' : (N : ℝ) ^ 7 ≤ (N : ℝ) ^ m := pow_le_pow_right₀ hNr hm
      linarith [dps_norm_sum (zf ((k : ℝ) * ℓ)), hzk.2.1]
    have hslab : 0 ≤ (k : ℝ) * ℓ ∧ (k : ℝ) * ℓ + ℓ ≤ 3 * sc eH N :=
      ⟨hst0, by linarith [hk1, hτ2, hℓH1]⟩
    have hEb : EStar * eP + eb ≤ 1 := by linarith [dpo_exp_7.2, dpo_exp_8.1]
    have hsc1 : sc 1 N = (N : ℝ) := by unfold sc; rw [Real.rpow_one]
    have h8 : sc (EStar * eP + eb) N ≤ (N : ℝ) := hsc1 ▸ dps_sc_mono hN1 hEb
    have hNm : (N : ℝ) ^ 7 ≤ (N : ℝ) ^ m := pow_le_pow_right₀ hNr hm
    have hN6 : (8 : ℝ) ≤ (N : ℝ) ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2N 6)
    have hNpos : 0 < (N : ℝ) ^ m := by positivity
    have hpow : (N : ℝ) ^ (-(m : ℝ)) * (N : ℝ) ^ m = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hN0]; simp
    have hBm : (N : ℝ) ^ (-(m : ℝ)) ≤ B ∧ B ≤ (N : ℝ) ^ m := by
      have hlow : (N : ℝ) ^ (-(m : ℝ)) ≤ sc eb N :=
        Real.rpow_le_rpow_of_exponent_le hNr (by linarith [dpo_exp_8.2.2.2.1])
      have hBsb : sc eb N ≤ B := by
        rw [hB]; have : (1 : ℝ) ≤ 8 * 2 ^ lf := by linarith
        nlinarith [mul_le_mul_of_nonneg_right this hBr.le]
      have hup1 : B ≤ 8 * sc (EStar * eP + eb) N := by
        calc B = 8 * 2 ^ lf * sc eb N := hB
          _ ≤ 8 * sc (EStar * eP) N * sc eb N := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqNe (by norm_num)) hBr.le
          _ = 8 * sc (EStar * eP + eb) N := by rw [dps_sc_add' hN1]; ring
      have h8N : 8 * (N : ℝ) ≤ (N : ℝ) ^ m := by
        have e7 : (N : ℝ) ^ 7 = (N : ℝ) * (N : ℝ) ^ 6 := by ring
        have := mul_le_mul_of_nonneg_left hN6 hN0.le
        linarith [hNm, e7]
      exact ⟨hlow.trans hBsb, by linarith [hup1, h8, h8N]⟩
    have hUm : (N : ℝ) ^ (-(m : ℝ)) ≤ Ut ∧ Ut ≤ (N : ℝ) ^ m := by
      have hlow : (N : ℝ) ^ (-(m : ℝ)) ≤ sc eU N :=
        Real.rpow_le_rpow_of_exponent_le hNr (by linarith [dpo_exp_8.2.2.2.2])
      refine ⟨by linarith [hlow, hUrelU, hUrelpos], ?_⟩
      have h4' : 4 * logScale N ^ 2 * ((N : ℝ) ^ (-(m : ℝ)) * (N : ℝ) ^ m) ≤ 1 * (N : ℝ) ^ m := by
        have := mul_le_mul_of_nonneg_right h7s hNpos.le
        linarith [this]
      rw [hpow] at h4'
      linarith [h4', hUL, hUt]
    have hOk := dph_ok D.φ D.t₀ N m (zf ((k : ℝ) * ℓ)) ((k : ℝ) * ℓ) ℓ B Ut hzn hslab hmesh hBm hUm
    -- the partner is hit by the restarted test of `j`
    have hdispH := hdisp.1
    have hiK : D.kind i ≠ Cls.secondary := hdispH.1
    have heh : H.eHat D uj j = 3 * (D.δ₀ j + H.Amax D uj j) := by
      unfold Entries.eHat; rw [if_neg hk]
    have heH : 0 ≤ H.eHat D uj j := by
      rw [heh]; linarith [dps_delta_nonneg hN2 D j, rh_Amax_nonneg D hPh H hH huj.1 j]
    have hown2 := hP.own.2
    have hjsum : D.δ₀ j + H.Amax D uj j ≤ 4 * 2 ^ lg * sc ed0 N := by
      have hm1 : D.δ₀ j ≤ max (D.δ₀ j) (H.Amax D uj j) := le_max_left _ _
      have hm2 : H.Amax D uj j ≤ max (D.δ₀ j) (H.Amax D uj j) := le_max_right _ _
      have e2 : (2 : ℝ) ^ (lg + 1) * sc ed0 N = 2 * 2 ^ lg * sc ed0 N := by ring
      linarith [hown2, hm1, hm2, e2]
    have hlev1 : (2 : ℝ) ^ lf * sc ed0 N ≤ H.Amax D (τ i) i := hlev.1
    have hAi2 : H.Amax D (τ i) i ≤ 2 * 2 ^ lf * sc ed0 N := by
      have e2 : (2 : ℝ) ^ (lf + 1) * sc ed0 N = 2 * 2 ^ lf * sc ed0 N := by ring
      linarith [hlev.2, e2]
    have hvn : ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ Ut := by
      have e2 : (2 : ℝ) ^ (lU + 1) * sc eU N = 2 * (2 ^ lU * sc eU N) := by ring
      rw [hUt, hUrel]; linarith [hsp.2, e2]
    have hAm : H.Amax D (τ i) j ≤ H.Amax D uj j := rh_Amax_mono D hPh hN2 H hH hu0 hτt.2 huj.2 j
    have hAm0 : 0 ≤ H.Amax D (τ i) j := rh_Amax_nonneg D hPh H hH hu0 j
    have hAj0 : 0 ≤ H.Amax D uj j := rh_Amax_nonneg D hPh H hH huj.1 j
    have bud := dps_budget (2 ^ lg) (2 ^ lf) (sc (EStar * eP) N) (sc ed0 N) (sc eH N) (sc eb N) (sc eU N)
      Urel Cf (τ i) ℓ K Ut (D.δ₀ i) (H.Amax D (τ i) i) (D.δ₀ j) (H.Amax D uj j) (H.Amax D (τ i) j)
      (H.eHat D uj j) ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ hq1 hp1 hqNe hpNe hsc0 hHr.le hBr.le (dps_sc_pos hN2 _).le
      hℓpos.le hpℓ hd0E hH1 hCf hUrelU hUt hu0 (by linarith) (dps_delta_nonneg hN2 D i) hdisp.1.2.2 hAi2
      (dps_delta_nonneg hN2 D j) hAj0 hjsum hAm hAm0 heh hvn (by linarith)
    have hBn : 3 * H.eHat D uj j * ℓ + sc eb N + 6 * sc eH N * (D.δ₀ i + H.Amax D (τ i) i) ≤ B := by
      rw [hB]; exact bud.1
    have hKn : 3 * H.eHat D uj j + (‖(D.γ 0 i).2 - (D.γ 0 j).2‖ + 2 * (Cf * τ i)
        + 3 * (D.δ₀ i + H.Amax D (τ i) i) + 3 * (D.δ₀ j + H.Amax D (τ i) j))
        + 3 * (D.δ₀ i + H.Amax D (τ i) i) ≤ K * Ut := bud.2
    refine ⟨by rw [htests]; exact hOk, τ i, ?_⟩
    rw [htests]
    exact dps_hit_one hC' D hPh hpad hN2 H hH uj hrbu huj j hk hje (zf ((k : ℝ) * ℓ)) ((k : ℝ) * ℓ) ℓ B Ut K
      (τ i) i hst0 ⟨hk1, hk2⟩ hτt.2 hdisp.1 hcl hzk.2.2 heH hBn hKn
  have hcount := dps_window D.φ D.t₀ K C (D.γ 0) D.O m hV _ τ tests ℓ B Ut s (4 * D2) (2 * sc eH N)
    hℓpos (by linarith) (by linarith [hHr]) hC (by rw [hUt]; linarith) hlen hBt hUtt hS hT
  rw [← hD2']
  exact hcount.trans (dps_w4 C c₂ hC hc₂ N hN2 D.β hβ lf lg lU hLpos (h5 N (by omega)) (h6 N (by omega))
    ℓ D2 B Ut M hD2' hℓ hB (by rw [hUt, hUrel]) hM')

/-- **Two separated families** (`dp_two` in the set-up of `dp_short`): the window bound `dp_short` gives the two
families `A₁, A₂ ⊆ Pn` of at least `M/4` partners with `τ i₁ + D'' ≤ τ i₂`, `D'' = H_s 2^lg/(2^(2lf) U³)`. -/
theorem dp_two (C c₂ : ℝ) (hC : 0 ≤ C) (hc₂ : 0 < c₂) (m : ℕ) (hm : 7 ≤ m) (K : ℝ) (hK3 : 3 ≤ K)
    (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad) (Kr CR : ℝ) (hKr : RegK T pad Cf cf Kr) (hCR : 0 < CR) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N,
      D.Ready T pad Cf cf m₀ m₁ Kr CR f → ∀ H : Entries N, H.IsHistory D →
      ∀ (j : Fin N) (uj : ℝ), D.kind j ≠ Cls.secondary → j ∉ D.O → uj ∈ Icc 0 D.tf → uj ≤ H.entry D j →
      ∀ (lg lf lU : ℕ) (M : ℝ) (Pn : Finset (Fin N)) (τ : Fin N → ℝ),
      2 ^ lf * sc ed0 N ≤ sc (eD EStar) N → 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N →
      M = c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * (charge N / D.ε)) →
      DpPartners D H j uj lg lf lU (sc eb N) M Pn τ →
      VisitOK D.φ D.t₀ (D.γ 0) D.O m K C →
      ∃ A₁ A₂ : Finset (Fin N), A₁ ⊆ Pn ∧ A₂ ⊆ Pn ∧ M / 4 ≤ (A₁.card : ℝ) ∧ M / 4 ≤ (A₂.card : ℝ) ∧
        ∀ i₁ ∈ A₁, ∀ i₂ ∈ A₂, τ i₁ + sc eH N * 2 ^ lg / ((2 ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3) ≤ τ i₂ := by
  obtain ⟨N₀, hN₀⟩ := dp_short C c₂ hC hc₂ m hm K hK3 T pad Cf cf m₀ m₁ hpadpos Kr CR hKr hCR
  refine ⟨N₀, fun f N hN hN2 D hR H hH j uj hk hjO huj hje lg lf lU M Pn τ hU1 hU2 hM hP hV => ?_⟩
  have hwin := hN₀ f N hN hN2 D hR H hH j uj hk hjO huj hje lg lf lU M Pn τ hU1 hU2 hM hP hV
  have hN1 : 1 ≤ N := by omega
  have hHr : 0 < sc eH N := dps_sc_pos hN2 _
  have hD0 : 0 ≤ sc eH N * 2 ^ lg / ((2 ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3) := by
    apply div_nonneg (mul_nonneg hHr.le (by positivity))
    exact mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by positivity) (dps_sc_pos hN2 _).le) 3)
  have hM0 : 0 ≤ M := by
    rw [hM, dps_s2 D hN1]
    have h1 : (0 : ℝ) ≤ 2 ^ lg * sc ed0 N := mul_nonneg (by positivity) (dps_sc_pos hN2 _).le
    have h2 : (0 : ℝ) ≤ 2 ^ lU * sc eU N := mul_nonneg (by positivity) (dps_sc_pos hN2 _).le
    exact div_nonneg (mul_nonneg (mul_nonneg hc₂.le h1) h2) (mul_nonneg (sq_nonneg _) (dps_sc_pos hN2 _).le)
  exact dp_two_of_window hP _ hD0 hM0 hwin

end ChaosF.Proofs

end
