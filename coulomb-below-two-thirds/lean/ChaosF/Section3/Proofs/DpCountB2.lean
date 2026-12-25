module

public import ChaosF.Section3.Proofs.DpOk
public import ChaosF.Section3.Proofs.DpHelp
public import ChaosF.Section3.Proofs.DpSetup

/-! # Part F, Section 3: numerics of the second term of case B (prefix `dpb2_`)

`dpb2_Y`: with `Y = N Hs B² U4 min(1,U4³)` (`B = 80 F h' d0 + 2 b₁`, `U4 = 4U`, `U ≤ 1`), one has
`Y ≤ mr · sc(-eP/1000) / 2` for `N` large, where `mr = P^g d₀ U / s₂` is the size of the partner sets.
The exponents are real numbers `fe, ge, Ue, xe` (logs of `P^f, P^g, U` and the grid exponent of `h'`),
and the margin `-1/20` is uniform in the admissible exponents (`dpb2_exp`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

lemma dpb2_le (N : ℕ) (hN : 2 ≤ N) (a b : ℝ) : sc a N ≤ sc b N ↔ a ≤ b := by
  unfold sc
  exact Real.rpow_le_rpow_left_iff (by exact_mod_cast (by omega : 1 < N))

lemma dpb2_eq (N : ℕ) (hN : 2 ≤ N) (q : ℝ) (hq : 0 < q) : sc (Real.log q / Real.log N) N = q := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlN : 0 < Real.log N := Real.log_pos hN1
  unfold sc
  rw [Real.rpow_def_of_pos (by linarith)]
  rw [show Real.log N * (Real.log q / Real.log N) = Real.log q by field_simp]
  exact Real.exp_log hq

lemma dpb2_sc_one (N : ℕ) : sc 1 N = N := by
  unfold sc; rw [Real.rpow_one]

/-- The exponent inequalities of the second term of case B, uniform in the admissible exponents. -/
lemma dpb2_exp (β fe ge Ue xe : ℝ) (_hβ1 : 7 / 10 ≤ β) (_hβ2 : β ≤ 739 / 1000)
    (hU1 : eU ≤ Ue) (hU2 : Ue ≤ 0) (hg : 0 ≤ ge) (_hf : 0 ≤ fe)
    (hB : fe + ge + Ue ≤ xiStar * eP)
    (hm1 : 19 / 10 * eP ≤ ge + ed0 + Ue - (β - 1)) (_hm2 : ge + ed0 + Ue - (β - 1) ≤ 6 * eP)
    (hx1 : ge + ed0 + Ue - (β - 1) - eP / 1000 - eP / 2000 ≤ xe)
    (_hx2 : xe ≤ ge + ed0 + Ue - (β - 1) - eP / 1000) :
    1 + eH + 2 * (max fe ge + eH - xe + ed0) + 4 * Ue - (ge + ed0 + Ue - (β - 1)) + eP / 1000 ≤ -1 / 20 ∧
    1 + eH + 2 * (eb - (ed0 - 2 * es β)) + 4 * Ue - (ge + ed0 + Ue - (β - 1)) + eP / 1000 ≤ -1 / 20 := by
  unfold es
  unfold eP eH eb ed0 eU xiStar eta at *
  simp only [max_def] at *
  split_ifs at * <;> constructor <;> linarith

set_option maxHeartbeats 800000 in
/-- The second term of case B is absorbed by `mr · sc(-eP/1000)`: `Y ≤ mr sc(-eP/1000) / 2`. -/
theorem dpb2_Y : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (β fe ge Ue xe F h' d0 b1 U Hs B U4 mr : ℝ),
    7 / 10 ≤ β → β ≤ 739 / 1000 → 0 ≤ fe → 0 ≤ ge → eU ≤ Ue → Ue ≤ 0 →
    fe + ge + Ue ≤ xiStar * eP →
    19 / 10 * eP ≤ ge + ed0 + Ue - (β - 1) → ge + ed0 + Ue - (β - 1) ≤ 6 * eP →
    ge + ed0 + Ue - (β - 1) - eP / 1000 - eP / 2000 ≤ xe →
    xe ≤ ge + ed0 + Ue - (β - 1) - eP / 1000 →
    0 ≤ F → F ≤ sc (max fe ge) N → h' = sc (eH - xe) N → d0 = sc ed0 N →
    b1 = sc (eb - (ed0 - 2 * es β)) N → U = sc Ue N → Hs = sc eH N →
    B = 80 * F * h' * d0 + 2 * b1 → U4 = 4 * U → mr = sc (ge + ed0 + Ue - (β - 1)) N →
    N * Hs * B ^ 2 * U4 * min 1 (U4 ^ 3) ≤ 1 / 2 * (mr * sc (-(1 / 1000) * eP) N) := by
  obtain ⟨A1, hA1⟩ := dpo_pow_small (4 * 3276800) (-(1 / 20)) (by norm_num)
  obtain ⟨A2, hA2⟩ := dpo_pow_small (4 * 2048) (-(1 / 20)) (by norm_num)
  refine ⟨max A1 A2, fun N hN hN2 β fe ge Ue xe F h' d0 b1 U Hs B U4 mr hβ1 hβ2 hf hg hU1 hU2 hB0 hm1 hm2
    hx1 hx2 hF0 hF hh' hd0 hb1 hU hHs hB hU4 hmr => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc1 : 4 * 3276800 * sc (-(1 / 20)) N ≤ 1 := hA1 N (le_trans (le_max_left _ _) hN)
  have hc2 : 4 * 2048 * sc (-(1 / 20)) N ≤ 1 := hA2 N (le_trans (le_max_right _ _) hN)
  obtain ⟨e1, e2⟩ := dpb2_exp β fe ge Ue xe hβ1 hβ2 hU1 hU2 hg hf hB0 hm1 hm2 hx1 hx2
  have hsN : ∀ a : ℝ, 0 ≤ sc a N := fun a => (dps_sc_pos hN2 a).le
  have hsM : ∀ a : ℝ, 0 ≤ sc a N * sc a N := fun a => mul_self_nonneg _
  have hmrp : 0 ≤ mr := by rw [hmr]; exact hsN _
  have hUnn : 0 ≤ U := by rw [hU]; exact hsN _
  obtain ⟨S1, hS1⟩ : ∃ S1 : ℝ, S1 = 1 + eH + (max fe ge + max fe ge) + ((eH - xe) + (eH - xe))
      + (ed0 + ed0) + (Ue + Ue + Ue + Ue) := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : ℝ, S2 = 1 + eH + ((eb - (ed0 - 2 * es β)) + (eb - (ed0 - 2 * es β)))
      + (Ue + Ue + Ue + Ue) := ⟨_, rfl⟩
  have hsc1 : sc S1 N = (N * sc eH N * (sc (eH - xe) N * sc (eH - xe) N) * (sc ed0 N * sc ed0 N)
      * (sc Ue N * sc Ue N * (sc Ue N * sc Ue N))) * (sc (max fe ge) N * sc (max fe ge) N) := by
    rw [hS1]; simp only [dps_sc_add' hN1, dpb2_sc_one]; ring
  have hsc2 : sc S2 N = (N * sc eH N * (sc (eb - (ed0 - 2 * es β)) N * sc (eb - (ed0 - 2 * es β)) N)
      * (sc Ue N * sc Ue N * (sc Ue N * sc Ue N))) := by
    rw [hS2]; simp only [dps_sc_add' hN1, dpb2_sc_one]; ring
  -- the exponent of the first branch is at most `-1/20` below `mr sc(-eP/1000)`
  have hW1 : sc S1 N ≤ mr * sc (-(1 / 1000) * eP) N * sc (-(1 / 20)) N := by
    have hsplit : sc S1 N = sc (ge + ed0 + Ue - (β - 1)) N * sc (-(1 / 1000) * eP) N
        * sc (S1 - (ge + ed0 + Ue - (β - 1) + -(1 / 1000) * eP)) N := by
      rw [← dps_sc_add' hN1, ← dps_sc_add' hN1]; congr 1; ring
    have hle : sc (S1 - (ge + ed0 + Ue - (β - 1) + -(1 / 1000) * eP)) N ≤ sc (-(1 / 20)) N :=
      (dpb2_le N hN2 _ _).2 (by rw [hS1]; linarith [e1])
    rw [hsplit, ← hmr]
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg (by rw [hmr]; exact hsN _) (hsN _))
  have hW2 : sc S2 N ≤ mr * sc (-(1 / 1000) * eP) N * sc (-(1 / 20)) N := by
    have hsplit : sc S2 N = sc (ge + ed0 + Ue - (β - 1)) N * sc (-(1 / 1000) * eP) N
        * sc (S2 - (ge + ed0 + Ue - (β - 1) + -(1 / 1000) * eP)) N := by
      rw [← dps_sc_add' hN1, ← dps_sc_add' hN1]; congr 1; ring
    have hle : sc (S2 - (ge + ed0 + Ue - (β - 1) + -(1 / 1000) * eP)) N ≤ sc (-(1 / 20)) N :=
      (dpb2_le N hN2 _ _).2 (by rw [hS2]; linarith [e2])
    rw [hsplit, ← hmr]
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg (by rw [hmr]; exact hsN _) (hsN _))
  -- the two branches of the bound of `Y`
  have hF2 : F ^ 2 ≤ sc (max fe ge) N * sc (max fe ge) N := by
    nlinarith [pow_le_pow_left₀ hF0 hF 2]
  have hX0 : 0 ≤ N * sc eH N * (sc (eH - xe) N * sc (eH - xe) N) * (sc ed0 N * sc ed0 N)
      * (sc Ue N * sc Ue N * (sc Ue N * sc Ue N)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hN0 (hsN _)) (hsM _)) (hsM _)) (mul_nonneg (hsM _) (hsM _))
  have hT1 : (N * sc eH N * (sc (eH - xe) N * sc (eH - xe) N) * (sc ed0 N * sc ed0 N)
      * (sc Ue N * sc Ue N * (sc Ue N * sc Ue N))) * F ^ 2 ≤ sc S1 N := by
    rw [hsc1]; exact mul_le_mul_of_nonneg_left hF2 hX0
  have hT2 : N * sc eH N * (sc (eb - (ed0 - 2 * es β)) N * sc (eb - (ed0 - 2 * es β)) N)
      * (sc Ue N * sc Ue N * (sc Ue N * sc Ue N)) = sc S2 N := hsc2.symm
  -- the bound of `Y` by the two branches
  have hmin : U4 * min 1 (U4 ^ 3) ≤ 256 * U ^ 4 := by
    have h1 : min 1 (U4 ^ 3) ≤ 64 * U ^ 3 := by
      calc min 1 (U4 ^ 3) ≤ U4 ^ 3 := min_le_right _ _
        _ = 64 * U ^ 3 := by rw [hU4]; ring
    have h2 : U4 * min 1 (U4 ^ 3) ≤ U4 * (64 * U ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (by rw [hU4]; linarith)
    calc U4 * min 1 (U4 ^ 3) ≤ U4 * (64 * U ^ 3) := h2
      _ = 256 * U ^ 4 := by rw [hU4]; ring
  have hB2 : B ^ 2 ≤ 2 * (80 * F * h' * d0) ^ 2 + 2 * (2 * b1) ^ 2 := by
    rw [hB]; nlinarith [sq_nonneg (80 * F * h' * d0 - 2 * b1)]
  have hNH : 0 ≤ N * Hs := mul_nonneg hN0 (by rw [hHs]; exact hsN _)
  have hY : N * Hs * B ^ 2 * U4 * min 1 (U4 ^ 3)
      ≤ (N * Hs) * (2 * (80 * F * h' * d0) ^ 2 + 2 * (2 * b1) ^ 2) * (256 * U ^ 4) := by
    calc N * Hs * B ^ 2 * U4 * min 1 (U4 ^ 3) = (N * Hs * B ^ 2) * (U4 * min 1 (U4 ^ 3)) := by ring
      _ ≤ (N * Hs * B ^ 2) * (256 * U ^ 4) := mul_le_mul_of_nonneg_left hmin (mul_nonneg hNH (sq_nonneg _))
      _ ≤ (N * Hs) * (2 * (80 * F * h' * d0) ^ 2 + 2 * (2 * b1) ^ 2) * (256 * U ^ 4) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2 hNH) (by positivity)
  have hYe : (N * Hs) * (2 * (80 * F * h' * d0) ^ 2 + 2 * (2 * b1) ^ 2) * (256 * U ^ 4)
      = 3276800 * ((N * sc eH N * (sc (eH - xe) N * sc (eH - xe) N) * (sc ed0 N * sc ed0 N)
      * (sc Ue N * sc Ue N * (sc Ue N * sc Ue N))) * F ^ 2)
      + 2048 * (N * sc eH N * (sc (eb - (ed0 - 2 * es β)) N * sc (eb - (ed0 - 2 * es β)) N)
      * (sc Ue N * sc Ue N * (sc Ue N * sc Ue N))) := by
    rw [hHs, hh', hd0, hb1, hU]; ring
  have hg0 : 0 ≤ mr * sc (-(1 / 1000) * eP) N := mul_nonneg hmrp (hsN _)
  have hk1 : 3276800 * sc (-(1 / 20)) N ≤ 1 / 4 := by linarith [hc1]
  have hk2 : 2048 * sc (-(1 / 20)) N ≤ 1 / 4 := by linarith [hc2]
  have hA' : 3276800 * sc S1 N ≤ mr * sc (-(1 / 1000) * eP) N * (1 / 4) := by
    calc 3276800 * sc S1 N ≤ 3276800 * (mr * sc (-(1 / 1000) * eP) N * sc (-(1 / 20)) N) :=
          mul_le_mul_of_nonneg_left hW1 (by norm_num)
      _ = (mr * sc (-(1 / 1000) * eP) N) * (3276800 * sc (-(1 / 20)) N) := by ring
      _ ≤ (mr * sc (-(1 / 1000) * eP) N) * (1 / 4) := mul_le_mul_of_nonneg_left hk1 hg0
  have hB' : 2048 * sc S2 N ≤ mr * sc (-(1 / 1000) * eP) N * (1 / 4) := by
    calc 2048 * sc S2 N ≤ 2048 * (mr * sc (-(1 / 1000) * eP) N * sc (-(1 / 20)) N) :=
          mul_le_mul_of_nonneg_left hW2 (by norm_num)
      _ = (mr * sc (-(1 / 1000) * eP) N) * (2048 * sc (-(1 / 20)) N) := by ring
      _ ≤ (mr * sc (-(1 / 1000) * eP) N) * (1 / 4) := mul_le_mul_of_nonneg_left hk2 hg0
  have hT1' : 3276800 * ((N * sc eH N * (sc (eH - xe) N * sc (eH - xe) N) * (sc ed0 N * sc ed0 N)
      * (sc Ue N * sc Ue N * (sc Ue N * sc Ue N))) * F ^ 2) ≤ 3276800 * sc S1 N :=
    mul_le_mul_of_nonneg_left hT1 (by norm_num)
  have hT2' : 2048 * (N * sc eH N * (sc (eb - (ed0 - 2 * es β)) N * sc (eb - (ed0 - 2 * es β)) N)
      * (sc Ue N * sc Ue N * (sc Ue N * sc Ue N))) = 2048 * sc S2 N := by rw [hT2]
  linarith [hY, hYe, hT1', hT2', hA', hB']

end ChaosF.Proofs

end
