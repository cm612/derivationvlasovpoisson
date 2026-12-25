module

public import ChaosF.Section3.Proofs.RfQA
public import ChaosF.Section3.Proofs.CpTubes

/-! # Part F, Section 3: the numerical conditions `rf_Num` of the refined estimate (FILE RfQB, prefix `rf_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

/-- The exponent of the maximal height `N^γ J₂`. -/
lemma rf_Jc_le {N : ℕ} (hN : 2 ≤ N) {g : ℝ} (h1 : cStar ≤ g) (h2 : g ≤ EStar) :
    1 ≤ J2 N g ∧ J2 N g ≤ rf_Jc N g ∧ rf_Jc N g ≤ (N : ℝ) ^ (1 / 50 : ℝ) := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx : (0 : ℝ) < N := by linarith
  obtain ⟨-, ⟨t2, t2'⟩⟩ := rf_T_range h1 h2
  have hP : (0:ℝ) < eP := by unfold eP eta; norm_num
  have hJ : 1 ≤ J2 N g := by
    unfold J2 sc
    exact Real.one_le_rpow hx1 (mul_nonneg (by linarith) hP.le)
  refine ⟨hJ, ?_, ?_⟩
  · unfold rf_Jc
    exact le_mul_of_one_le_left (le_trans zero_le_one hJ) (Real.one_le_rpow hx1 (by norm_num))
  · unfold rf_Jc J2 sc
    rw [← Real.rpow_add hx]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    have h3 : (ChaosF.S3.T2 g / 3 - 1 / 1000) * eP ≤ (29216 / 30000 - 1 / 1000) * eP :=
      mul_le_mul_of_nonneg_right (by linarith) hP.le
    have h4 : (1 / 100000 : ℝ) + (29216 / 30000 - 1 / 1000) * eP ≤ 1 / 50 := by
      unfold eP eta; norm_num
    linarith

/-- The margin of the gain term: `N^γ J₂³ N^(5·10⁻⁵) ≤ P^{T₂}`. -/
lemma rf_J3 {N : ℕ} (hN : 2 ≤ N) (g : ℝ) :
    (N : ℝ) ^ (1 / 20000 : ℝ) * (rf_Jc N g * (J2 N g) ^ 2) ≤ sc (Tr false g * eP) N ∧
    (J2 N g) ^ 3 ≤ (N : ℝ) ^ (1 / 20000 : ℝ) * (rf_Jc N g * (J2 N g) ^ 2) := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx : (0 : ℝ) < N := by linarith
  have hJ : 0 < J2 N g := Real.rpow_pos_of_pos hx _
  constructor
  · have e : (N : ℝ) ^ (1 / 20000 : ℝ) * (rf_Jc N g * (J2 N g) ^ 2) =
        (N : ℝ) ^ (1 / 20000 + 1 / 100000 + 3 * ((ChaosF.S3.T2 g / 3 - 1 / 1000) * eP)) := by
      have e3 : (J2 N g) ^ 3 = (N : ℝ) ^ (3 * ((ChaosF.S3.T2 g / 3 - 1 / 1000) * eP)) := by
        unfold J2 sc
        rw [← Real.rpow_mul_natCast hx.le, mul_comm]; norm_num
      rw [Real.rpow_add hx, Real.rpow_add hx, ← e3]
      unfold rf_Jc; ring
    have e2 : sc (Tr false g * eP) N = (N : ℝ) ^ (ChaosF.S3.T2 g * eP) := rfl
    rw [e, e2]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    have h : (1 / 20000 : ℝ) + 1 / 100000 ≤ 3 / 1000 * eP := by unfold eP eta; norm_num
    linarith
  · have h1 : J2 N g ≤ rf_Jc N g := by
      unfold rf_Jc
      exact le_mul_of_one_le_left hJ.le (Real.one_le_rpow hx1 (by norm_num))
    have h2 : (J2 N g) ^ 3 ≤ rf_Jc N g * (J2 N g) ^ 2 := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    refine h2.trans (le_mul_of_one_le_left ?_ (Real.one_le_rpow hx1 (by norm_num)))
    exact mul_nonneg (le_trans hJ.le h1) (sq_nonneg _)

/-- The number of dyadic scales. -/
noncomputable def rf_Kc (N : ℕ) : ℕ := ⌈20 * logScale N⌉₊

lemma rf_Kc_le {N : ℕ} (hN : 2 ≤ N) : (rf_Kc N : ℝ) + 1 ≤ 22 * logScale N := by
  have hL := rf_one_le_log hN
  have := Nat.ceil_lt_add_one (show 0 ≤ 20 * logScale N by linarith)
  unfold rf_Kc
  linarith

lemma rf_Kc_pow {N : ℕ} (hN : 2 ≤ N) : (N : ℝ) ^ 13 ≤ 2 ^ rf_Kc N := by
  have hx : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL := rf_one_le_log hN
  have h5 : Real.log (N : ℝ) ≤ logScale N := Real.log_le_log hx (by linarith : (N : ℝ) ≤ 2 * N)
  have h6 : 20 * logScale N ≤ (rf_Kc N : ℝ) := Nat.le_ceil _
  have h2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have e1 : (N : ℝ) ^ 13 = Real.exp (13 * Real.log N) := by
    have h : (13 : ℝ) * Real.log N = Real.log ((N : ℝ) ^ 13) := by rw [Real.log_pow]; norm_num
    rw [h, Real.exp_log (pow_pos hx 13)]
  have e2 : (2 : ℝ) ^ rf_Kc N = Real.exp ((rf_Kc N : ℝ) * Real.log 2) := by
    have h : (rf_Kc N : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ rf_Kc N) := by rw [Real.log_pow]
    rw [h, Real.exp_log (pow_pos two_pos _)]
  rw [e1, e2]
  refine Real.exp_le_exp.2 ?_
  have h7 : 20 * logScale N * 0.69 ≤ (rf_Kc N : ℝ) * Real.log 2 :=
    mul_le_mul h6 h2.le (by norm_num) (Nat.cast_nonneg _)
  linarith

/-- **The numerical conditions** of the refined estimate on a block, for `N` large. -/
theorem rf_q_num (Cv : ℝ) (hCv : 0 ≤ Cv) : ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ (D : Block N) (g U : ℝ),
    cStar ≤ g → g ≤ EStar → BetaRange D.β → 1 ≤ D.k →
    D.k * (charge N / D.ε / sc eW N ^ 2) ≤ (N : ℝ) ^ (-(1 / 100000 : ℝ)) →
    sc eW N ≤ U → (logScale N) ^ 2 * sc eW N ≤ U / 16 → U ≤ (N : ℝ) ^ 5 →
    ∀ B : rf_Box, B.U = U → B.w = sc eW N / J2 N g → B.a = thetaR N false g / max 1 U →
      rf_Num N (rf_par D g) B (J2 N g) D.k Cv (Cv * (1 + logScale N ^ 3 * (charge N / D.ε ^ 2)))
        (Cv * (N : ℝ) ^ (-(10 : ℝ))) ((N : ℝ) ^ 3) (rf_Kc N) := by
  obtain ⟨N₁, h₁⟩ := rf_logbig (1000 * Cv + 100)
  obtain ⟨N₂, h₂⟩ := rf_polylog (600 * Cv) (1 / 50) 3 (by norm_num)
  obtain ⟨N₃, h₃⟩ := rf_polylog 1 (1 / 100000) 8 (by norm_num)
  refine ⟨max (max N₁ N₂) N₃, fun N hN hN2 D g U hg1 hg2 hβ hk hsmall hWU hLW hU5 B hBU hBw hBa => ?_⟩
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx : (0 : ℝ) < N := by linarith
  have hx2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hLbig := h₁ N (by omega)
  have hL100 : 100 ≤ logScale N := by linarith
  have hL1 : 1 ≤ logScale N := by linarith
  set L := logScale N with hLdef
  obtain ⟨hJ21, hJ2J, hJup⟩ := rf_Jc_le hN2 hg1 hg2
  set J := rf_Jc N g with hJdef
  have hJ1 : 1 ≤ J := hJ21.trans hJ2J
  have hJ0 : 0 ≤ J := le_trans zero_le_one hJ1
  have hε : 0 < D.ε := block_eps_pos D hN2
  have hW : 0 < sc eW N := Real.rpow_pos_of_pos hx _
  have hcharge : 0 < charge N := by
    change 0 < (N : ℝ)⁻¹
    exact inv_pos.2 hx
  have hU : 0 < U := lt_of_lt_of_le hW hWU
  have hβ1 : 7 / 10 ≤ D.β := hβ.1
  have hβ2 : D.β ≤ 739 / 1000 := hβ.2
  set W := sc eW N with hWdef
  set ε := D.ε with hεdef
  set q := charge N with hqdef
  have hεe : ε = (N : ℝ) ^ (-D.β) := rfl
  have hqe : q = (N : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; rfl
  have hWe : W = (N : ℝ) ^ eW := rfl
  have heW : eW = -(80276 / 1000000 : ℝ) := by unfold eW eta; norm_num
  have hlam : 0 < q / ε / W ^ 2 := div_pos (div_pos hcharge hε) (pow_pos hW 2)
  have hη : 0 < L ^ (-(8 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hηe : L ^ (-(8 : ℝ)) = (L ^ 8)⁻¹ := by
    rw [Real.rpow_neg (by linarith)]; norm_num
  have hL8 : L ≤ L ^ 8 := le_self_pow₀ hL1 (by norm_num)
  have hL80 : 0 < L ^ 8 := pow_pos (by linarith) 8
  have hrp : ∀ y z : ℝ, y ≤ z → (N : ℝ) ^ y ≤ (N : ℝ) ^ z :=
    fun y z h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have h8N : L ^ 8 ≤ (N : ℝ) ^ (1 / 100000 : ℝ) := by
    have := h₃ N (by omega)
    rwa [one_mul] at this
  have hJ2sq : J ^ 2 ≤ (N : ℝ) ^ (1 / 25 : ℝ) := by
    refine (pow_le_pow_left₀ hJ0 hJup 2).trans (le_of_eq ?_)
    rw [← Real.rpow_mul_natCast hx.le]; norm_num
  have hJN : J ≤ (N : ℝ) := by
    refine hJup.trans ((hrp _ 1 (by norm_num)).trans (le_of_eq (Real.rpow_one _)))
  -- `λ J² ≤ N^(-1/20)`
  have hlamJ : q / ε / W ^ 2 * J ^ 2 ≤ (N : ℝ) ^ (-(1 / 20 : ℝ)) := by
    have e : q / ε / W ^ 2 = (N : ℝ) ^ (-1 + D.β - 2 * eW) := by
      rw [hqe, hεe, hWe, ← Real.rpow_natCast ((N : ℝ) ^ eW) 2, ← Real.rpow_mul hx.le,
        ← Real.rpow_sub hx, ← Real.rpow_sub hx]
      congr 1; push_cast; ring
    rw [e]
    refine (mul_le_mul_of_nonneg_left hJ2sq (Real.rpow_nonneg hx.le _)).trans ?_
    rw [← Real.rpow_add hx]
    exact hrp _ _ (by rw [heW]; linarith)
  have hτ : (rf_par D g).τ0 = ε / W := rfl
  have hbig : (N : ℝ) ^ 13 ≤ 2 ^ rf_Kc N := rf_Kc_pow hN2
  have hNpow : ∀ n : ℕ, n ≤ 13 → (N : ℝ) ^ n ≤ 2 ^ rf_Kc N :=
    fun n hn => (pow_le_pow_right₀ hx1 hn).trans hbig
  have hWinv : 1 / W ≤ (N : ℝ) := by
    have e : 1 / W = (N : ℝ) ^ (-eW) := by rw [hWe, Real.rpow_neg hx.le, one_div]
    rw [e]
    exact (hrp _ 1 (by rw [heW]; norm_num)).trans (le_of_eq (Real.rpow_one _))
  have hεinv : 1 / ε ≤ (N : ℝ) := by
    have e : 1 / ε = (N : ℝ) ^ D.β := by rw [hεe, Real.rpow_neg hx.le, one_div, inv_inv]
    rw [e]
    exact (hrp _ 1 (by linarith)).trans (le_of_eq (Real.rpow_one _))
  have hcomm : ∀ c : ℝ, 0 ≤ c → ∀ d : ℝ, 0 < d → 1 / d ≤ (N : ℝ) → c / d ≤ c * N := by
    intro c hc d _ h
    have e : c / d = c * (1 / d) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h hc
  have h2N3 : 2 * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := by
    rw [pow_succ' (N : ℝ) 3]
    exact mul_le_mul_of_nonneg_right hx2 (by positivity)
  refine
    { logN := hL100
      par := ⟨hε, hW, hlam, hJ1, hη, ?_⟩
      eta_eq := rfl
      C1_nn := hCv
      C1_small := ?_
      Ea_nn := ?_
      ev_nn := mul_nonneg hCv (Real.rpow_nonneg hx.le _)
      ext_small := ?_
      one_le_k := hk
      lam_k := ?_
      lam_J := ?_
      one_le_J0 := hJ21
      J0_le := hJ2J
      w_eq := hBw
      W_le_U := by rw [hBU]; exact hWU
      Lw := ?_
      slabs := ?_
      logR := ?_
      tail := ?_
      Xm_nn := by positivity
      K_v := ?_
      K_J := hJN.trans (le_of_eq_of_le (pow_one _).symm (hNpow 1 (by norm_num)))
      K_R := ?_ }
  · change L ^ (-(8 : ℝ)) ≤ 1
    rw [hηe]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  · change 1000 * (Cv * L ^ (-(8 : ℝ))) ≤ 1
    have e : 1000 * (Cv * L ^ (-(8 : ℝ))) = 1000 * Cv / L ^ 8 := by rw [hηe]; ring
    rw [e, div_le_one hL80]
    linarith
  · exact mul_nonneg hCv (add_nonneg zero_le_one (mul_nonneg (pow_nonneg (by linarith) 3)
      (div_nonneg hcharge.le (sq_nonneg _))))
  · change (Cv * (1 + L ^ 3 * (q / ε ^ 2)) * J * (ε / W) + Cv * (N : ℝ) ^ (-(10 : ℝ))) * J ≤ W / 200
    have e : (Cv * (1 + L ^ 3 * (q / ε ^ 2)) * J * (ε / W) + Cv * (N : ℝ) ^ (-(10 : ℝ))) * J =
        Cv * (J ^ 2 * (ε / W) + L ^ 3 * (J ^ 2 * (q / ε / W)) + (N : ℝ) ^ (-(10 : ℝ)) * J) := by
      field_simp
    rw [e]
    have t1 : J ^ 2 * (ε / W) ≤ (N : ℝ) ^ (-(11 / 100 : ℝ)) := by
      have e1 : ε / W = (N : ℝ) ^ (-D.β - eW) := by rw [hεe, hWe, ← Real.rpow_sub hx]
      rw [e1]
      refine (mul_le_mul_of_nonneg_right hJ2sq (Real.rpow_nonneg hx.le _)).trans ?_
      rw [← Real.rpow_add hx]
      exact hrp _ _ (by rw [heW]; linarith)
    have t2 : J ^ 2 * (q / ε / W) ≤ (N : ℝ) ^ (-(11 / 100 : ℝ)) := by
      have e1 : q / ε / W = (N : ℝ) ^ (-1 + D.β - eW) := by
        rw [hqe, hεe, hWe, ← Real.rpow_sub hx, ← Real.rpow_sub hx]
        congr 1; ring
      rw [e1]
      refine (mul_le_mul_of_nonneg_right hJ2sq (Real.rpow_nonneg hx.le _)).trans ?_
      rw [← Real.rpow_add hx]
      exact hrp _ _ (by rw [heW]; linarith)
    have t3 : (N : ℝ) ^ (-(10 : ℝ)) * J ≤ (N : ℝ) ^ (-(11 / 100 : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left hJup (Real.rpow_nonneg hx.le _)).trans ?_
      rw [← Real.rpow_add hx]
      exact hrp _ _ (by norm_num)
    set z := (N : ℝ) ^ (-(11 / 100 : ℝ)) with hz
    have hz0 : 0 ≤ z := Real.rpow_nonneg hx.le _
    have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
    have hsum : J ^ 2 * (ε / W) + L ^ 3 * (J ^ 2 * (q / ε / W)) + (N : ℝ) ^ (-(10 : ℝ)) * J ≤
        3 * L ^ 3 * z := by
      have a1 : J ^ 2 * (ε / W) ≤ L ^ 3 * z := t1.trans (le_mul_of_one_le_left hz0 hL3)
      have a2 := mul_le_mul_of_nonneg_left t2 (le_trans zero_le_one hL3)
      have a3 : (N : ℝ) ^ (-(10 : ℝ)) * J ≤ L ^ 3 * z := t3.trans (le_mul_of_one_le_left hz0 hL3)
      linarith
    refine (mul_le_mul_of_nonneg_left hsum hCv).trans ?_
    have h600 := h₂ N (by omega)
    have h4 : (N : ℝ) ^ (1 / 50 : ℝ) * z ≤ W := by
      rw [hz, hWe, ← Real.rpow_add hx]
      exact hrp _ _ (by rw [heW]; norm_num)
    have h5 := (mul_le_mul_of_nonneg_right h600 hz0).trans h4
    have e2 : Cv * (3 * L ^ 3 * z) = 600 * Cv * L ^ 3 * z / 200 := by ring
    rw [e2]
    exact div_le_div_of_nonneg_right h5 (by norm_num)
  · change q / ε / W ^ 2 * D.k ≤ L ^ (-(8 : ℝ))
    rw [mul_comm, hηe]
    refine hsmall.trans ?_
    rw [Real.rpow_neg hx.le]
    exact inv_anti₀ hL80 h8N
  · change q / ε / W ^ 2 * J ^ 2 ≤ L ^ (-(8 : ℝ))
    refine hlamJ.trans ?_
    rw [hηe, Real.rpow_neg hx.le]
    exact inv_anti₀ hL80 (h8N.trans (hrp _ _ (by norm_num)))
  · change L ^ 2 * (W / J2 N g) ≤ B.U / 16
    rw [hBU]
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_self hW.le hJ21) (sq_nonneg _)) hLW
  · obtain ⟨-, -, -, -, -, -, -, hJθ, -⟩ := rf_scales (β := D.β) hN2 hg1 hg2 hβ1 false
    have e : B.a * max 1 B.U = thetaR N false g := by
      rw [hBa, hBU]
      exact div_mul_cancel₀ _ (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    rw [e]
    exact hJθ
  · change Real.log (2 + 2 * ((N : ℝ) ^ 6 + (N : ℝ) ^ 3) / ε) ≤ 100 * L
    have h36 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 6 := pow_le_pow_right₀ hx1 (by norm_num)
    have h1 : 2 * ((N : ℝ) ^ 6 + (N : ℝ) ^ 3) / ε ≤ 4 * (N : ℝ) ^ 7 := by
      refine (hcomm _ (by positivity) ε hε hεinv).trans ?_
      have e : 4 * (N : ℝ) ^ 7 = 4 * (N : ℝ) ^ 6 * N := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith) hx.le
    have h2 : 2 + 2 * ((N : ℝ) ^ 6 + (N : ℝ) ^ 3) / ε ≤ (N : ℝ) ^ 10 := by
      have h8 : (8 : ℝ) ≤ (N : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx2 3
        norm_num at this; linarith
      have h7 : (1 : ℝ) ≤ (N : ℝ) ^ 7 := one_le_pow₀ hx1
      have e : (N : ℝ) ^ 10 = (N : ℝ) ^ 3 * (N : ℝ) ^ 7 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right h8 (le_trans zero_le_one h7)
      linarith
    have hpos : 0 < 2 + 2 * ((N : ℝ) ^ 6 + (N : ℝ) ^ 3) / ε := by
      have := div_nonneg (by positivity : (0:ℝ) ≤ 2 * ((N : ℝ) ^ 6 + (N : ℝ) ^ 3)) hε.le
      linarith
    have h4 := Real.log_le_log hpos h2
    rw [Real.log_pow] at h4
    have h5 : Real.log (N : ℝ) ≤ L := Real.log_le_log hx (by linarith : (N : ℝ) ≤ 2 * N)
    push_cast at h4
    linarith
  · change B.U * J / W * Real.exp (-(L) ^ 2 / 4) ≤ 1
    rw [hBU]
    have hexp : Real.exp (-(L) ^ 2 / 4) ≤ ((N : ℝ) ^ 8)⁻¹ := by
      have h5 : Real.log (N : ℝ) ≤ L := Real.log_le_log hx (by linarith : (N : ℝ) ≤ 2 * N)
      have h8 : (8 : ℝ) * Real.log N = Real.log ((N : ℝ) ^ 8) := by rw [Real.log_pow]; norm_num
      have e : ((N : ℝ) ^ 8)⁻¹ = Real.exp (-(8 * Real.log N)) := by
        rw [Real.exp_neg, h8, Real.exp_log (pow_pos hx 8)]
      rw [e]
      refine Real.exp_le_exp.2 ?_
      have h64 : 32 * L ≤ L ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    have h1 : U * J / W ≤ (N : ℝ) ^ 7 := by
      refine (hcomm _ (mul_nonneg hU.le hJ0) W hW hWinv).trans ?_
      have e : (N : ℝ) ^ 7 = (N : ℝ) ^ 5 * N * N := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hU5 hJN hJ0 (by positivity)) hx.le
    refine (mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)).trans ?_
    have e : (N : ℝ) ^ 7 * ((N : ℝ) ^ 8)⁻¹ = (N : ℝ)⁻¹ := by field_simp
    rw [e]
    exact inv_le_one_of_one_le₀ hx1
  · change 2 * (N : ℝ) ^ 3 / W ≤ 2 ^ rf_Kc N
    refine (hcomm _ (by positivity) W hW hWinv).trans ?_
    refine (mul_le_mul_of_nonneg_right h2N3 hx.le).trans ?_
    rw [← pow_succ]
    exact hNpow 5 (by norm_num)
  · change 1 + 2 * (N : ℝ) ^ 3 / ε ≤ 2 ^ rf_Kc N
    have h1 : 2 * (N : ℝ) ^ 3 / ε ≤ (N : ℝ) ^ 5 := by
      refine (hcomm _ (by positivity) ε hε hεinv).trans ?_
      refine (mul_le_mul_of_nonneg_right h2N3 hx.le).trans (le_of_eq ?_)
      ring
    have h2 : 1 + (N : ℝ) ^ 5 ≤ (N : ℝ) ^ 6 := by
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 5 := one_le_pow₀ hx1
      have e : (N : ℝ) ^ 6 = N * (N : ℝ) ^ 5 := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right hx2 (le_trans zero_le_one h3)
      linarith
    exact (add_le_add le_rfl h1).trans (h2.trans (hNpow 6 (by norm_num)))

end ChaosF.Proofs
