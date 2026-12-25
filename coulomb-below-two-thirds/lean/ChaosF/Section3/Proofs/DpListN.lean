module

public import ChaosF.Section3.Proofs.DpOk

/-! # Part F, Section 3: numerical side conditions of `dp_list` (prefix `dpn_`), part 1

Real-number lemmas with `sc e N = N ^ e`: products of scales (`dpn_prod`, `dpn_absorb1`, `dpn_absorb`),
the upper bound of the cell speed `U` from the inequality of the likelihood (`dpn_N0`, `dpn_Ubd`), the eventual
exponent inequalities (`dpn_eventual`), and the two budgets `hBud`, `hKbud` of `dp_list`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 Filter Topology

lemma dpn_prod {N : ℕ} (hN : 1 ≤ N) (a b : ℝ) : sc a N * sc b N = sc (a + b) N :=
  (dps_sc_add hN a b).symm

lemma dpn_ev {c e : ℝ} (he : e < 0) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c * sc e N ≤ 1 :=
  dpo_pow_small c e he

lemma dpn_ge_one {N : ℕ} (hN : 1 ≤ N) {e : ℝ} (he : 0 ≤ e) : 1 ≤ sc e N :=
  Real.one_le_rpow (by exact_mod_cast hN) he

/-- `c · N^a ≤ N^x` once `c · N^(a - x) ≤ 1`. -/
lemma dpn_absorb1 {N : ℕ} (hN : 2 ≤ N) (c a x : ℝ) (h : c * sc (a - x) N ≤ 1) :
    c * sc a N ≤ sc x N := by
  have hN1 : 1 ≤ N := by omega
  have h1 : sc a N = sc x N * sc (a - x) N := by
    rw [dpn_prod hN1]; congr 1; ring
  have hx : 0 ≤ sc x N := (dps_sc_pos hN x).le
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h hx]

/-- The `4`-th root of a power bound. -/
lemma dpn_root4 {N : ℕ} (hN : 1 ≤ N) {Z e : ℝ} (hZ : 0 ≤ Z) (h : Z ^ 4 ≤ sc e N) :
    Z ≤ sc (e / 4) N := by
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hpow : sc (e / 4) N ^ 4 = sc e N := by
    unfold sc
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    congr 1; push_cast; ring
  have hnn : 0 ≤ sc (e / 4) N := by unfold sc; positivity
  have h4 : Z ^ 4 ≤ sc (e / 4) N ^ 4 := by rw [hpow]; exact h
  exact (pow_le_pow_iff_left₀ hZ hnn (by norm_num : (4 : ℕ) ≠ 0)).1 h4

/-- The upper bound of `U` from the inequality of the likelihood (`U ≥ 1` case, `Pf, Pξ ≥ 1`). -/
lemma dpn_N0 {N : ℕ} (hN : 2 ≤ N) {Pf Pg Pξ b Hs U n y D2 : ℝ}
    (hPf : 1 ≤ Pf) (hPg : 1 ≤ Pg) (hPξ : 1 ≤ Pξ) (hb : 0 < b) (hHs : 0 < Hs) (hHsdef : Hs = sc eH N)
    (hU : 1 ≤ U) (hn : 1 ≤ n)
    (hy : y = 40 * Pg * max 1 U⁻¹ * Pξ * b) (hD2 : D2 = Hs * Pg / (Pf ^ 2 * U ^ 3))
    (hQ2 : (N : ℝ) * n ^ 2 * (4 * U) ^ 2 * y ^ 4 * (3 * Hs) * 4 / D2 ^ 2
      ≤ likelihoodScale N * sc (-(2 / 10000) * eP) N) :
    U ^ 2 * Pf * Pξ * b ≤ sc ((ep + eH - 1) / 4) N := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hU0 : U ≠ 0 := by intro h; linarith
  have hHs0 : Hs ≠ 0 := hHs.ne'
  have hPf0 : Pf ≠ 0 := by intro h; linarith
  have hPg0 : Pg ≠ 0 := by intro h; linarith
  have hmax : max 1 U⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ hU)
  have hs : sc (-(2 / 10000) * eP) N ≤ 1 :=
    dps_sc_le_one hN1 (by have := dp_eP_pos; linarith)
  have hp : likelihoodScale N = sc ep N := rfl
  have hp0 : 0 < likelihoodScale N := by rw [hp]; exact dps_sc_pos hN _
  have hC : (N : ℝ) * n ^ 2 * (4 * U) ^ 2 * y ^ 4 * (3 * Hs) * 4 / D2 ^ 2
      = (N : ℝ) * n ^ 2 * Pg ^ 2 * (16 * 12 * 40 ^ 4) * (U ^ 2 * Pf * Pξ * b) ^ 4 / Hs := by
    rw [hy, hD2, hmax]
    field_simp
    ring
  rw [hC, div_le_iff₀ hHs] at hQ2
  set Z := U ^ 2 * Pf * Pξ * b with hZdef
  have hZ0 : 0 ≤ Z := by
    rw [hZdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg U) (by linarith)) (by linarith)) hb.le
  have hf : 1 ≤ n ^ 2 * Pg ^ 2 * (16 * 12 * 40 ^ 4 : ℝ) := by
    have h1 : 1 ≤ n ^ 2 := by nlinarith
    have h2 : 1 ≤ Pg ^ 2 := by nlinarith
    have h3 : (1 : ℝ) ≤ 16 * 12 * 40 ^ 4 := by norm_num
    nlinarith
  have hZ4 : 0 ≤ (N : ℝ) * Z ^ 4 := by positivity
  have h2 : (N : ℝ) * Z ^ 4 ≤ (N : ℝ) * n ^ 2 * Pg ^ 2 * (16 * 12 * 40 ^ 4) * Z ^ 4 := by
    have := mul_le_mul_of_nonneg_left hf hZ4
    nlinarith
  have h3 : likelihoodScale N * sc (-(2 / 10000) * eP) N * Hs ≤ likelihoodScale N * Hs := by
    nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hp0.le hHs.le)]
  have hsum : likelihoodScale N * Hs = sc (ep + eH - 1) N * N := by
    have h2' : sc (1 : ℝ) N = N := by unfold sc; exact Real.rpow_one _
    calc likelihoodScale N * Hs = sc ep N * sc eH N := by rw [hp, hHsdef]
      _ = sc (ep + eH) N := dpn_prod hN1 ep eH
      _ = sc (ep + eH - 1 + 1) N := by congr 1; ring
      _ = sc (ep + eH - 1) N * sc 1 N := (dpn_prod hN1 _ _).symm
      _ = sc (ep + eH - 1) N * N := by rw [h2']
  have h5 : (N : ℝ) * Z ^ 4 ≤ sc (ep + eH - 1) N * N := by
    have := le_trans h2 (le_trans hQ2 (le_trans h3 (le_of_eq hsum)))
    exact this
  have h6 : Z ^ 4 ≤ sc (ep + eH - 1) N := by
    refine le_of_mul_le_mul_left ?_ hN0
    exact h5.trans (le_of_eq (mul_comm _ _))
  exact dpn_root4 hN1 hZ0 h6

/-- The upper bound `U ≤ N^(1/10)`, for every `U > 0`. -/
lemma dpn_Ubd {N : ℕ} (hN : 2 ≤ N) {Pf Pg Pξ b Hs U n y D2 : ℝ}
    (hPf : 1 ≤ Pf) (hPg : 1 ≤ Pg) (hPξ : 1 ≤ Pξ) (hb : 0 < b) (hbdef : b = sc eb N) (hHs : 0 < Hs)
    (hHsdef : Hs = sc eH N)
    (hU0 : 0 < U) (hn : 1 ≤ n)
    (hy : y = 40 * Pg * max 1 U⁻¹ * Pξ * b) (hD2 : D2 = Hs * Pg / (Pf ^ 2 * U ^ 3))
    (hQ2 : (N : ℝ) * n ^ 2 * (4 * U) ^ 2 * y ^ 4 * (3 * Hs) * 4 / D2 ^ 2
      ≤ likelihoodScale N * sc (-(2 / 10000) * eP) N) :
    U ≤ sc (1 / 10) N := by
  have hN1 : 1 ≤ N := by omega
  by_cases h1 : 1 ≤ U
  · have hZ := dpn_N0 hN hPf hPg hPξ hb hHs hHsdef h1 hn hy hD2 hQ2
    have hbU : U ^ 2 * b ≤ sc ((ep + eH - 1) / 4) N := by
      have hU2 : 0 ≤ U ^ 2 * b := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Pf * Pξ by nlinarith) hU2]
    have hm : sc ((ep + eH - 1) / 4) N ≤ sc (1 / 5) N * b := by
      rw [hbdef, dpn_prod hN1]
      exact dps_sc_mono hN1 (by simp only [ep, eH, eb, eta]; norm_num)
    have hsq : U ^ 2 ≤ sc (1 / 5) N := by
      refine le_of_mul_le_mul_right ?_ hb
      linarith
    have hs2 : sc (1 / 10) N ^ 2 = sc (1 / 5) N := by
      rw [sq, dpn_prod hN1]; congr 1; norm_num
    have hs0 : 0 ≤ sc (1 / 10) N := (dps_sc_pos hN _).le
    exact (pow_le_pow_iff_left₀ hU0.le hs0 (by norm_num : (2 : ℕ) ≠ 0)).1 (by rw [hs2]; exact hsq)
  · push_neg at h1
    have := dpn_ge_one hN1 (e := 1 / 10) (by norm_num)
    linarith

/-- The eventual exponent inequalities (all true for `N` large; `sc e N = N^e`). -/
lemma dpn_eventual (Cf : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    100 * sc (ed0 + eH) N ≤ sc eb N ∧
    72 * sc (ed0 + EStar * eP) N ≤ sc eU N ∧
    4 * |Cf| * sc eH N ≤ sc eU N ∧
    80 * sc (EStar * eP + (ep + eH - 1) / 4) N ≤ sc eH N ∧
    80 * sc (EStar * eP + EStar * eP + xiStar * eP + eb) N ≤ sc eH N ∧
    40 * sc (EStar * eP + -eU + xiStar * eP + eb) N ≤ 1 ∧
    10 * sc (EStar * eP + xiStar * eP + eb) N ≤ sc (eH + 2 * eU) N ∧
    10 * sc (EStar * eP + xiStar * eP + eb) N ≤ sc eH N ∧
    10 * sc (EStar * eP + eb) N ≤ sc (eH + eU) N ∧
    4 * sc (1 / 10) N ≤ sc 1 N := by
  obtain ⟨A1, h1⟩ := dpn_ev (c := 100) (e := ed0 + eH - eb) (by norm_num [ed0, eH, eb, eta])
  obtain ⟨A2, h2⟩ := dpn_ev (c := 72) (e := ed0 + EStar * eP - eU)
    (by norm_num [ed0, EStar, eP, eU, eta])
  obtain ⟨A3, h3⟩ := dpn_ev (c := 4 * |Cf|) (e := eH - eU) (by norm_num [eH, eU, eta])
  obtain ⟨A4, h4⟩ := dpn_ev (c := 80) (e := EStar * eP + (ep + eH - 1) / 4 - eH)
    (by norm_num [EStar, eP, ep, eH, eta])
  obtain ⟨A5, h5⟩ := dpn_ev (c := 80) (e := EStar * eP + EStar * eP + xiStar * eP + eb - eH)
    (by norm_num [EStar, eP, xiStar, eb, eH, eta])
  obtain ⟨A6, h6⟩ := dpn_ev (c := 40) (e := EStar * eP + -eU + xiStar * eP + eb)
    (by norm_num [EStar, eP, eU, xiStar, eb, eta])
  obtain ⟨A7, h7⟩ := dpn_ev (c := 10) (e := EStar * eP + xiStar * eP + eb - (eH + 2 * eU))
    (by norm_num [EStar, eP, xiStar, eb, eH, eU, eta])
  obtain ⟨A8, h8⟩ := dpn_ev (c := 10) (e := EStar * eP + xiStar * eP + eb - eH)
    (by norm_num [EStar, eP, xiStar, eb, eH, eta])
  obtain ⟨A9, h9⟩ := dpn_ev (c := 10) (e := EStar * eP + eb - (eH + eU))
    (by norm_num [EStar, eP, eb, eH, eU, eta])
  obtain ⟨A10, h10⟩ := dpn_ev (c := 4) (e := 1 / 10 - 1) (by norm_num)
  refine ⟨A1 + A2 + A3 + A4 + A5 + A6 + A7 + A8 + A9 + A10 + 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dpn_absorb1 hN2 100 _ _ (h1 N (by omega))
  · exact dpn_absorb1 hN2 72 _ _ (h2 N (by omega))
  · exact dpn_absorb1 hN2 (4 * |Cf|) _ _ (h3 N (by omega))
  · exact dpn_absorb1 hN2 80 _ _ (h4 N (by omega))
  · exact dpn_absorb1 hN2 80 _ _ (h5 N (by omega))
  · exact h6 N (by omega)
  · exact dpn_absorb1 hN2 10 _ _ (h7 N (by omega))
  · exact dpn_absorb1 hN2 10 _ _ (h8 N (by omega))
  · exact dpn_absorb1 hN2 10 _ _ (h9 N (by omega))
  · exact dpn_absorb1 hN2 4 _ _ (h10 N (by omega))


/-- The budget `hBud` of `dp_list`: `3 ê a + b + 6 H_s X ≤ y`. -/
lemma dpn_bud {N : ℕ} (hN : 2 ≤ N) {Pf Pg Pξ b Hs U a y E X d0 : ℝ}
    (hPf : 1 ≤ Pf) (hPg : 1 ≤ Pg) (hPξ : 1 ≤ Pξ) (hHs : 0 ≤ Hs) (hU : 0 < U) (ha0 : 0 ≤ a)
    (hE : E ≤ 12 * Pf * d0) (hX : X ≤ 4 * Pg * d0) (hd0 : 0 ≤ d0) (hb : 0 ≤ b)
    (ha : a = Hs * min 1 (Pg * (min 1 U)⁻¹ * Pξ / Pf))
    (hy : y = 40 * Pg * max 1 U⁻¹ * Pξ * b)
    (hdH : d0 * Hs ≤ b / 100) :
    3 * E * a + b + 6 * Hs * X ≤ y := by
  have hmin : (min 1 U)⁻¹ = max 1 U⁻¹ := by
    rcases le_total U 1 with h | h
    · have h1 : 1 ≤ U⁻¹ := by rw [← one_div, le_div_iff₀ hU]; linarith
      rw [min_eq_right h, max_eq_right h1]
    · rw [min_eq_left h, max_eq_left (inv_le_one_of_one_le₀ h)]; norm_num
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = Pg * max 1 U⁻¹ * Pξ := ⟨_, rfl⟩
  have hM : 1 ≤ max 1 U⁻¹ := le_max_left _ _
  have hPM : 1 ≤ Pg * max 1 U⁻¹ :=
    le_trans (by linarith) (mul_le_mul hPg hM zero_le_one (by linarith))
  have hP1 : 1 ≤ P := by
    rw [hPdef]; exact le_trans (by linarith) (mul_le_mul hPM hPξ zero_le_one (by linarith))
  have hPg' : Pg ≤ P := by
    have h1' : Pg ≤ Pg * max 1 U⁻¹ := le_mul_of_one_le_right (by linarith) hM
    have h2' : Pg * max 1 U⁻¹ ≤ Pg * max 1 U⁻¹ * Pξ :=
      le_mul_of_one_le_right (by linarith) hPξ
    rw [hPdef]; linarith
  have hy' : y = 40 * P * b := by rw [hy, hPdef]; ring
  have hPf0 : 0 < Pf := by linarith
  have ha' : a ≤ Hs * (P / Pf) := by
    rw [ha, hmin, hPdef]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hHs
  have h1 : Pf * a ≤ Hs * P := by
    calc Pf * a ≤ Pf * (Hs * (P / Pf)) := mul_le_mul_of_nonneg_left ha' hPf0.le
      _ = Hs * P := by field_simp
  have s1 : E * a ≤ 12 * Pf * d0 * a := mul_le_mul_of_nonneg_right hE ha0
  have s2 : d0 * (Pf * a) ≤ d0 * (Hs * P) := mul_le_mul_of_nonneg_left h1 hd0
  have s3 : d0 * Hs * P ≤ b / 100 * P := mul_le_mul_of_nonneg_right hdH (by linarith)
  have s4 : 6 * Hs * X ≤ 6 * Hs * (4 * Pg * d0) := mul_le_mul_of_nonneg_left hX (by linarith)
  have s5 : Pg * (d0 * Hs) ≤ Pg * (b / 100) := mul_le_mul_of_nonneg_left hdH (by linarith)
  have s6 : b ≤ P * b := by nlinarith
  have s7 : Pg * b ≤ P * b := by nlinarith
  rw [hy']
  nlinarith

/-- The budget `hKbud` of `dp_list`. -/
lemma dpn_kbud {N : ℕ} (hN : 2 ≤ N) {Pf Pg E Xi Xj d0 U τ Hs Cf K W : ℝ}
    (hPf : 0 ≤ Pf) (hPg : 0 ≤ Pg) (hd0 : 0 ≤ d0) (hU : 0 < U) (hK : 3 ≤ K) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ 2 * Hs) (hE : E ≤ 12 * Pf * d0) (hXi : Xi ≤ 4 * Pf * d0) (hXj : Xj ≤ 4 * Pg * d0)
    (hPfW : Pf * d0 ≤ W) (hPgW : Pg * d0 ≤ W) (hW : 72 * W ≤ U) (hCf : 4 * |Cf| * Hs ≤ U) :
    3 * E + (2 * U + 2 * (Cf * τ) + 3 * Xi + 3 * Xj) + 3 * Xj ≤ K * (4 * U) := by
  have hcf : Cf * τ ≤ |Cf| * (2 * Hs) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self Cf) hτ0)
      (mul_le_mul_of_nonneg_left hτ (abs_nonneg Cf))
  have hK4 : 4 * U ≤ K * (4 * U) := by nlinarith
  have s1 : Pf * d0 * 36 ≤ 36 * W := by nlinarith
  linarith

end ChaosF.Proofs

end
