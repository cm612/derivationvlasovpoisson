module
public import ChaosF.Section4.Proofs.TrpBounds

/-! # `triple_sum_test`, the exponents of the centred estimate (helper prefix `ctrC_`)

All exponents are multiples of `η = 10⁻⁶`; `x = N` is a real `≥ 2`. -/

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- A polylogarithmic constant is below `N^{1000 η}` eventually. -/
theorem ctrC_L (Cb : ℝ) (m : ℕ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    |Cb * ChaosF.logScale N ^ m| ≤ (N : ℝ) ^ (1000 * ChaosF.eta) := by
  set δ : ℝ := 1 / (10000 * ((m : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  set C₁ : ℝ := |Cb| * 2 / δ ^ m with hC₁
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  obtain ⟨N₀, hN₀⟩ := trp_rpow_small (c := 9 / 10000) (by norm_num) (δ := 1 / (C₁ + 1)) (by positivity)
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNx : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hx0 : (0 : ℝ) < N := by linarith
  have hlog0 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ δ / δ := Real.log_le_rpow_div (by linarith) hδ0
  have hpow2 : ((2 * (N : ℝ)) ^ δ / δ) ^ m = (2 * (N : ℝ)) ^ (δ * (m : ℝ)) / δ ^ m := by
    rw [div_pow, ← Real.rpow_natCast ((2 * (N : ℝ)) ^ δ), ← Real.rpow_mul (by positivity)]
  have hdm : δ * (m : ℝ) ≤ 1 / 10000 := by
    rw [hδ, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hA : (2 * (N : ℝ)) ^ (δ * (m : ℝ)) ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hdm
  have hB : (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 10000 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hx0.le]
    have h2 : (2 : ℝ) ^ (1 / 10000 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 10000 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hlogm : (Real.log (2 * (N : ℝ))) ^ m ≤ 2 * (N : ℝ) ^ (1 / 10000 : ℝ) / δ ^ m := by
    calc (Real.log (2 * (N : ℝ))) ^ m ≤ ((2 * (N : ℝ)) ^ δ / δ) ^ m := pow_le_pow_left₀ hlog0 hlog m
      _ = (2 * (N : ℝ)) ^ (δ * (m : ℝ)) / δ ^ m := hpow2
      _ ≤ (2 * (N : ℝ)) ^ (1 / 10000 : ℝ) / δ ^ m := by gcongr
      _ ≤ 2 * (N : ℝ) ^ (1 / 10000 : ℝ) / δ ^ m := by gcongr
  have hbound : |Cb * Real.log (2 * (N : ℝ)) ^ m| ≤ C₁ * (N : ℝ) ^ (1 / 10000 : ℝ) := by
    rw [abs_mul, abs_pow, abs_of_nonneg hlog0]
    calc |Cb| * Real.log (2 * (N : ℝ)) ^ m ≤ |Cb| * (2 * (N : ℝ) ^ (1 / 10000 : ℝ) / δ ^ m) :=
          mul_le_mul_of_nonneg_left hlogm (abs_nonneg _)
      _ = C₁ * (N : ℝ) ^ (1 / 10000 : ℝ) := by rw [hC₁]; ring
  have hv := hN₀ N (le_trans (le_max_left _ _) hN)
  set c : ℝ := 9 / 10000 with hc
  have hu : 0 < (N : ℝ) ^ c := by positivity
  have huv : (N : ℝ) ^ c * (N : ℝ) ^ (-c) = 1 := by
    rw [← Real.rpow_add hx0]; simp
  have hv' : (N : ℝ) ^ (-c) * (C₁ + 1) < 1 := (lt_div_iff₀ (by positivity)).1 hv
  have hC : C₁ ≤ (N : ℝ) ^ c := by
    by_contra hcon
    push_neg at hcon
    have hnn : 0 ≤ (N : ℝ) ^ (-c) := by positivity
    nlinarith
  calc |Cb * ChaosF.logScale N ^ m| = |Cb * Real.log (2 * (N : ℝ)) ^ m| := by
        unfold ChaosF.logScale RepulsiveChaos.logScale; rfl
    _ ≤ C₁ * (N : ℝ) ^ (1 / 10000 : ℝ) := hbound
    _ ≤ (N : ℝ) ^ c * (N : ℝ) ^ (1 / 10000 : ℝ) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (N : ℝ) ^ (1000 * ChaosF.eta) := by
        rw [← Real.rpow_add hx0, hc]; congr 1; norm_num [ChaosF.eta]

/-- `4 ≤ x^c` for `x ≥ 2^1000` once `2 ≤ 1000 c`. -/
theorem ctrC_four (x c : ℝ) (hx : (2 : ℝ) ^ (1000 : ℕ) ≤ x) (hc0 : 0 ≤ c) (hc : 2 ≤ 1000 * c) :
    4 ≤ x ^ c := by
  have h1 : (2 : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ ((1000 : ℝ) * c) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hc)
  have h2 : (2 : ℝ) ^ ((1000 : ℝ) * c) = ((2 : ℝ) ^ (1000 : ℝ)) ^ c := by
    rw [← Real.rpow_mul (by norm_num)]
  have h3 : ((2 : ℝ) ^ (1000 : ℝ)) ^ c ≤ x ^ c :=
    Real.rpow_le_rpow (by positivity) (by rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hx) hc0
  have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  linarith

/-- `scH N = N^{-260880 η}`. -/
theorem ctrC_scH (N : ℕ) : scH N = (N : ℝ) ^ (-(260880 * eta)) := by
  unfold scH powScale; congr 1; push_cast; ring

/-- The exponent of `trpW`. -/
theorem ctrC_trpW {N : ℕ} (I : Step N) (E : Env) (hN : 2 ≤ N) (hε : E.ε N = (N : ℝ) ^ (-E.β))
    (hh : I.h = scH N) :
    trpW I E = (N : ℝ) ^ (-1 + -(260880 * eta) + E.β * 2 + 10350 * eta * eta) := by
  have hx : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hcharge : |charge N| = (N : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; unfold charge; rw [abs_of_pos (by positivity)]
  have hrs : trpRs E N = E.ε N * (N : ℝ) ^ (-(10350 * eta)) := by
    unfold trpRs powScale; congr 1; congr 1; push_cast; ring
  have hq : E.ε N / trpRs E N = (N : ℝ) ^ (10350 * eta) := by
    rw [hrs, Real.rpow_neg hx.le]
    have : E.ε N ≠ 0 := by rw [hε]; positivity
    have : ((N : ℝ) ^ (10350 * eta))⁻¹ ≠ 0 := by positivity
    field_simp
  have hqs : (E.ε N / trpRs E N) ^ sigmaStar = (N : ℝ) ^ (10350 * eta * eta) := by
    rw [hq, ← Real.rpow_mul hx.le]; unfold sigmaStar; rfl
  have hεpow : (E.ε N ^ 2)⁻¹ = (N : ℝ) ^ (E.β * 2) := by
    rw [hε, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_neg hx.le]
    congr 1; ring
  have hfin : trpW I E = (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (-(260880 * eta)) * (N : ℝ) ^ (E.β * 2)
      * (N : ℝ) ^ (10350 * eta * eta) := by
    unfold trpW
    rw [hcharge, hh, ctrC_scH, hεpow, hqs]
  rw [hfin, ← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]

/-- The bound `a0 ≤ 2 N^{-242882 η}` on the exterior scale. -/
theorem ctrC_a0 (N : ℕ) (hN : 2 ≤ N) :
    0 ≤ a0 (Step.dFlat N) N ∧ a0 (Step.dFlat N) N ≤ 2 * (N : ℝ) ^ (-(242882 * eta)) := by
  have hx : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hd : Step.dFlat N = (N : ℝ) ^ (-(378559 * eta)) := by
    unfold Step.dFlat scd powScale; rw [← Real.rpow_add hx]; congr 1; push_cast; ring
  have hd2 : (Step.dFlat N) ^ 2 = (N : ℝ) ^ (-(757118 * eta)) := by
    rw [hd, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; ring
  have hc : charge N / (Step.dFlat N) ^ 2 = (N : ℝ) ^ (-(242882 * eta)) := by
    rw [hd2]
    unfold charge
    rw [← Real.rpow_neg_one, ← Real.rpow_sub hx]
    congr 1
    norm_num [ChaosF.eta]
  have h1 : scD N * likelihoodScale N ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (-(242882 * eta)) := by
    unfold scD likelihoodScale
    rw [← Real.rpow_mul hx.le, ← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [ChaosF.eta])
  have hnn : 0 ≤ scD N * likelihoodScale N ^ (1 / 3 : ℝ) := by
    unfold scD likelihoodScale; positivity
  have hc0 : 0 ≤ charge N / (Step.dFlat N) ^ 2 := by
    unfold charge; positivity
  unfold a0
  refine ⟨add_nonneg hnn hc0, ?_⟩
  rw [hc]
  linarith [h1]

/-- The two numerical inequalities of `ctr_num`, for real data with the exponent bounds. -/
theorem ctrC_key (x L s a0 W E' D : ℝ) (hx : (2 : ℝ) ^ (1000 : ℕ) ≤ x)
    (hL : |L| ≤ x ^ (1000 * ChaosF.eta)) (hs : s = x ^ (-(260880 * ChaosF.eta))) (hs0 : 0 < s)
    (ha0 : 0 ≤ a0) (ha0' : a0 ≤ 2 * x ^ (-(242882 * ChaosF.eta)))
    (hW : 0 ≤ W) (hW' : W ≤ x ^ (217130 * ChaosF.eta))
    (hE : 0 ≤ E') (hE' : E' ≤ x ^ (74 * ChaosF.eta))
    (hD : x * D = L * s ^ 2 * E') :
    (L * s * a0) * (L * W + x * D) ≤ s * x ^ (-(20000 * ChaosF.eta)) ∧
    (L * s) * (L * x * W * D + 3 * x ^ 2 * D ^ 2) ≤
      x ^ (100315 * ChaosF.eta - 20000 * ChaosF.eta) * s ^ 2 := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (one_le_pow₀ (by norm_num)) hx
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  have hη0 : 0 < ChaosF.eta := by unfold ChaosF.eta; norm_num
  have hη : ChaosF.eta = 1 / 1000000 := rfl
  have hsE : s ^ 2 * E' ≤ x ^ (217130 * ChaosF.eta) := by
    calc s ^ 2 * E' ≤ s ^ 2 * x ^ (74 * ChaosF.eta) := mul_le_mul_of_nonneg_left hE' (sq_nonneg _)
      _ = x ^ (2 * (-(260880 * ChaosF.eta)) + 74 * ChaosF.eta) := by
          rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
          congr 1; push_cast; ring
      _ ≤ x ^ (217130 * ChaosF.eta) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hP0 : 0 ≤ W + s ^ 2 * E' := add_nonneg hW (mul_nonneg (sq_nonneg _) hE)
  have hP : W + s ^ 2 * E' ≤ 2 * x ^ (217130 * ChaosF.eta) := by linarith
  have hL2 : L ^ 2 ≤ x ^ (2000 * ChaosF.eta) := by
    rw [← sq_abs L]
    calc |L| ^ 2 ≤ (x ^ (1000 * ChaosF.eta)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hL 2
      _ = x ^ (2000 * ChaosF.eta) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have h4 : (4 : ℝ) ≤ x ^ (3752 * ChaosF.eta) :=
    ctrC_four x (3752 * ChaosF.eta) hx (by linarith) (by rw [hη]; norm_num)
  have hA : a0 * (W + s ^ 2 * E') ≤ (2 * x ^ (-(242882 * ChaosF.eta))) * (2 * x ^ (217130 * ChaosF.eta)) :=
    mul_le_mul ha0' hP hP0 (mul_nonneg (by norm_num) (Real.rpow_nonneg hx0.le _))
  have hT : L ^ 2 * (a0 * (W + s ^ 2 * E')) ≤ x ^ (-(20000 * ChaosF.eta)) := by
    calc L ^ 2 * (a0 * (W + s ^ 2 * E'))
        ≤ x ^ (2000 * ChaosF.eta) * ((2 * x ^ (-(242882 * ChaosF.eta))) * (2 * x ^ (217130 * ChaosF.eta))) :=
          mul_le_mul hL2 hA (mul_nonneg ha0 hP0) (Real.rpow_nonneg hx0.le _)
      _ = 4 * x ^ (2000 * ChaosF.eta + -(242882 * ChaosF.eta) + 217130 * ChaosF.eta) := by
          rw [Real.rpow_add hx0 (2000 * ChaosF.eta + -(242882 * ChaosF.eta)) (217130 * ChaosF.eta),
            Real.rpow_add hx0 (2000 * ChaosF.eta) (-(242882 * ChaosF.eta))]
          ring
      _ = 4 * x ^ (-(23752 * ChaosF.eta)) := by
          rw [show 2000 * ChaosF.eta + -(242882 * ChaosF.eta) + 217130 * ChaosF.eta
            = -(23752 * ChaosF.eta) by ring]
      _ ≤ x ^ (3752 * ChaosF.eta) * x ^ (-(23752 * ChaosF.eta)) :=
          mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hx0.le _)
      _ = x ^ (-(20000 * ChaosF.eta)) := by
          rw [← Real.rpow_add hx0]; congr 1; ring
  refine ⟨?_, ?_⟩
  · rw [hD]
    calc (L * s * a0) * (L * W + L * s ^ 2 * E') = s * (L ^ 2 * (a0 * (W + s ^ 2 * E'))) := by ring
      _ ≤ s * x ^ (-(20000 * ChaosF.eta)) := mul_le_mul_of_nonneg_left hT hs0.le
  · have e2 : (L * s) * (L * x * W * D + 3 * x ^ 2 * D ^ 2)
        = s ^ 2 * (L ^ 3 * (s * E' * (W + 3 * s ^ 2 * E'))) := by
      have : L * x * W * D + 3 * x ^ 2 * D ^ 2 = L * W * (x * D) + 3 * (x * D) ^ 2 := by ring
      rw [this, hD]; ring
    rw [e2]
    have hQ0 : 0 ≤ s * E' * (W + 3 * s ^ 2 * E') :=
      mul_nonneg (mul_nonneg hs0.le hE) (add_nonneg hW (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hE))
    have hsE' : s * E' ≤ x ^ (-(260880 * ChaosF.eta) + 74 * ChaosF.eta) := by
      rw [hs, Real.rpow_add hx0 (-(260880 * ChaosF.eta)) (74 * ChaosF.eta)]
      exact mul_le_mul_of_nonneg_left hE' (Real.rpow_nonneg hx0.le _)
    have hWs : W + 3 * s ^ 2 * E' ≤ 4 * x ^ (217130 * ChaosF.eta) := by
      have : 3 * s ^ 2 * E' = 3 * (s ^ 2 * E') := by ring
      rw [this]; linarith
    have hQ : s * E' * (W + 3 * s ^ 2 * E') ≤ 4 * x ^ (-(43676 * ChaosF.eta)) := by
      calc s * E' * (W + 3 * s ^ 2 * E')
          ≤ x ^ (-(260880 * ChaosF.eta) + 74 * ChaosF.eta) * (4 * x ^ (217130 * ChaosF.eta)) :=
            mul_le_mul hsE' hWs (add_nonneg hW (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hE))
              (Real.rpow_nonneg hx0.le _)
        _ = 4 * x ^ (-(260880 * ChaosF.eta) + 74 * ChaosF.eta + 217130 * ChaosF.eta) := by
            rw [Real.rpow_add hx0 (-(260880 * ChaosF.eta) + 74 * ChaosF.eta) (217130 * ChaosF.eta)]
            ring
        _ = 4 * x ^ (-(43676 * ChaosF.eta)) := by
            rw [show -(260880 * ChaosF.eta) + 74 * ChaosF.eta + 217130 * ChaosF.eta
              = -(43676 * ChaosF.eta) by ring]
    have hL3 : L ^ 3 ≤ x ^ (3000 * ChaosF.eta) := by
      calc L ^ 3 ≤ |L ^ 3| := le_abs_self _
        _ = |L| ^ 3 := abs_pow L 3
        _ ≤ (x ^ (1000 * ChaosF.eta)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hL 3
        _ = x ^ (3000 * ChaosF.eta) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
    have hfin : x ^ (3000 * ChaosF.eta) * (4 * x ^ (-(43676 * ChaosF.eta)))
        ≤ x ^ (100315 * ChaosF.eta - 20000 * ChaosF.eta) := by
      calc x ^ (3000 * ChaosF.eta) * (4 * x ^ (-(43676 * ChaosF.eta)))
          = 4 * x ^ (3000 * ChaosF.eta + -(43676 * ChaosF.eta)) := by
            rw [Real.rpow_add hx0 (3000 * ChaosF.eta) (-(43676 * ChaosF.eta))]; ring
        _ ≤ x ^ (3752 * ChaosF.eta) * x ^ (3000 * ChaosF.eta + -(43676 * ChaosF.eta)) :=
            mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hx0.le _)
        _ = x ^ (3752 * ChaosF.eta + (3000 * ChaosF.eta + -(43676 * ChaosF.eta))) :=
            (Real.rpow_add hx0 _ _).symm
        _ ≤ x ^ (100315 * ChaosF.eta - 20000 * ChaosF.eta) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hkey : L ^ 3 * (s * E' * (W + 3 * s ^ 2 * E')) ≤ x ^ (100315 * ChaosF.eta - 20000 * ChaosF.eta) :=
      (mul_le_mul hL3 hQ hQ0 (Real.rpow_nonneg hx0.le _)).trans hfin
    calc s ^ 2 * (L ^ 3 * (s * E' * (W + 3 * s ^ 2 * E')))
        ≤ s ^ 2 * x ^ (100315 * ChaosF.eta - 20000 * ChaosF.eta) :=
          mul_le_mul_of_nonneg_left hkey (sq_nonneg _)
      _ = x ^ (100315 * ChaosF.eta - 20000 * ChaosF.eta) * s ^ 2 := mul_comm _ _

end ChaosF.Proofs
