module
public import ChaosF.Section4.Proofs.TrpMeanFinB

/-! # `trp_mean_stmt`: the exponents of the two-body bound and of the remainders (helper prefix `trp_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical Filter Topology

/-- The square root of `N p` with `p = N^{100315 η}`. -/
theorem trp_sqrt_NP {N : ℕ} (hN : 2 ≤ N) :
    Real.sqrt ((N : ℝ) * trpPw N 100315) = trpPw N 550157.5 := by
  rw [trp_X_pow (N := N), trpPw_mul hN, trpPw_sqrt hN]
  norm_num

/-- The square root of `B M` with `B = Cb N^{-1025448 η}`, `M = Cm N^{-1782566 η}`. -/
theorem trp_sqrt_BM {N : ℕ} (hN : 2 ≤ N) {Cb Cm : ℝ} (hCb : 0 ≤ Cb) (hCm : 0 ≤ Cm) :
    Real.sqrt ((Cb * trpPw N (-1025448)) * (Cm * trpPw N (-1782566)))
      = Real.sqrt (Cb * Cm) * trpPw N (-1404007) := by
  rw [show (Cb * trpPw N (-1025448)) * (Cm * trpPw N (-1782566))
      = (Cb * Cm) * (trpPw N (-1025448) * trpPw N (-1782566)) by ring, trpPw_mul hN,
    Real.sqrt_mul (mul_nonneg hCb hCm), trpPw_sqrt hN]
  norm_num

/-- **The two-body bound in exponents.** The mean-part sum is at most `2 Cβ N^{-161125 η}` (the
term `N²β`) plus a constant times `N^{-232408 η}`. -/
theorem trp_mean_num {N : ℕ} (hN : 2 ≤ N) {p B M β : ℝ} (Cb Cm Cβ CT : ℝ)
    (hCb : 0 ≤ Cb) (hCm : 0 ≤ Cm) (hCβ : 0 ≤ Cβ) (hCT : 0 ≤ CT)
    (hp : p = trpPw N 100315) (hB : B = Cb * trpPw N (-1025448)) (hM : M = Cm * trpPw N (-1782566))
    (hβ : β = 2 * Cβ * trpPw N (-2161125)) :
    (N : ℝ) ^ 2 * β + CT * ((N : ℝ) * Real.sqrt (N * p) * M
        + N * (Real.sqrt p * Real.sqrt (B * M) + p * M + p ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (B * M)
          + p ^ 2 / N * B))
      ≤ 2 * Cβ * trpPw N (-161125) + CT * (2 * Cm + 2 * Real.sqrt (Cb * Cm) + Cb) * trpPw N (-232408) := by
  subst hp hB hM hβ
  have hs : 0 ≤ Real.sqrt (Cb * Cm) := Real.sqrt_nonneg _
  have hP : ∀ a : ℝ, a ≤ -232408 → trpPw N a ≤ trpPw N (-232408) := fun a ha => trpPw_le hN ha
  -- the five terms of the two-body bound
  have V0 : (N : ℝ) ^ 2 * (2 * Cβ * trpPw N (-2161125)) = 2 * Cβ * trpPw N (-161125) := by
    rw [trp_X_pow (N := N), trpPw_pow hN 2 1000000,
      show trpPw N ((2 : ℕ) * 1000000 : ℝ) * (2 * Cβ * trpPw N (-2161125))
        = 2 * Cβ * (trpPw N ((2 : ℕ) * 1000000 : ℝ) * trpPw N (-2161125)) by ring,
      trpPw_mul hN]
    norm_num
  have V1 : (N : ℝ) * Real.sqrt (N * trpPw N 100315) * (Cm * trpPw N (-1782566))
      = Cm * trpPw N (-232408.5) := by
    rw [trp_sqrt_NP hN, trp_X_pow (N := N),
      show trpPw N 1000000 * trpPw N 550157.5 * (Cm * trpPw N (-1782566))
        = Cm * (trpPw N 1000000 * trpPw N 550157.5 * trpPw N (-1782566)) by ring,
      trpPw_mul hN, trpPw_mul hN]
    norm_num
  have V2 : (N : ℝ) * (Real.sqrt (trpPw N 100315) * Real.sqrt ((Cb * trpPw N (-1025448)) * (Cm * trpPw N (-1782566))))
      = Real.sqrt (Cb * Cm) * trpPw N (-353849.5) := by
    rw [trp_sqrt_BM hN hCb hCm, trpPw_sqrt hN, trp_X_pow (N := N),
      show trpPw N 1000000 * (trpPw N (100315 / 2) * (Real.sqrt (Cb * Cm) * trpPw N (-1404007)))
        = Real.sqrt (Cb * Cm) * (trpPw N 1000000 * trpPw N (100315 / 2) * trpPw N (-1404007)) by ring,
      trpPw_mul hN, trpPw_mul hN]
    norm_num
  have V3 : (N : ℝ) * (trpPw N 100315 * (Cm * trpPw N (-1782566))) = Cm * trpPw N (-682251) := by
    rw [trp_X_pow (N := N),
      show trpPw N 1000000 * (trpPw N 100315 * (Cm * trpPw N (-1782566)))
        = Cm * (trpPw N 1000000 * trpPw N 100315 * trpPw N (-1782566)) by ring,
      trpPw_mul hN, trpPw_mul hN]
    norm_num
  have V4 : (N : ℝ) * (trpPw N 100315 ^ (3 / 2 : ℝ) / Real.sqrt N
        * Real.sqrt ((Cb * trpPw N (-1025448)) * (Cm * trpPw N (-1782566))))
      = Real.sqrt (Cb * Cm) * trpPw N (-753534.5) := by
    rw [trpPw_rpow hN, trp_sqrt_BM hN hCb hCm, trp_X_pow (N := N), trpPw_sqrt hN, div_eq_mul_inv,
      ← trpPw_neg hN, show trpPw N 1000000 * (trpPw N (3 / 2 * 100315) * trpPw N (-(1000000 / 2))
        * (Real.sqrt (Cb * Cm) * trpPw N (-1404007)))
        = Real.sqrt (Cb * Cm) * (trpPw N 1000000 * trpPw N (3 / 2 * 100315) * trpPw N (-(1000000 / 2))
          * trpPw N (-1404007)) by ring, trpPw_mul hN, trpPw_mul hN, trpPw_mul hN]
    norm_num
  have V5 : (N : ℝ) * (trpPw N 100315 ^ 2 / N * (Cb * trpPw N (-1025448))) = Cb * trpPw N (-824818) := by
    rw [trpPw_pow hN 2 100315, trp_X_pow (N := N), div_eq_mul_inv, ← trpPw_neg hN,
      show trpPw N 1000000 * (trpPw N ((2 : ℕ) * 100315) * trpPw N (-1000000) * (Cb * trpPw N (-1025448)))
        = Cb * (trpPw N 1000000 * trpPw N ((2 : ℕ) * 100315) * trpPw N (-1000000) * trpPw N (-1025448))
          by ring, trpPw_mul hN, trpPw_mul hN, trpPw_mul hN]
    norm_num
  have m1 := mul_le_mul_of_nonneg_left (hP (-232408.5) (by norm_num)) hCm
  have m2 := mul_le_mul_of_nonneg_left (hP (-353849.5) (by norm_num)) hs
  have m3 := mul_le_mul_of_nonneg_left (hP (-682251) (by norm_num)) hCm
  have m4 := mul_le_mul_of_nonneg_left (hP (-753534.5) (by norm_num)) hs
  have m5 := mul_le_mul_of_nonneg_left (hP (-824818) (by norm_num)) hCb
  have hin : Cm * trpPw N (-232408.5) + (Real.sqrt (Cb * Cm) * trpPw N (-353849.5) + Cm * trpPw N (-682251)
      + Real.sqrt (Cb * Cm) * trpPw N (-753534.5) + Cb * trpPw N (-824818))
      ≤ (2 * Cm + 2 * Real.sqrt (Cb * Cm) + Cb) * trpPw N (-232408) := by
    linarith
  calc (N : ℝ) ^ 2 * (2 * Cβ * trpPw N (-2161125)) + CT * ((N : ℝ) * Real.sqrt (N * trpPw N 100315)
        * (Cm * trpPw N (-1782566))
        + N * (Real.sqrt (trpPw N 100315) * Real.sqrt ((Cb * trpPw N (-1025448)) * (Cm * trpPw N (-1782566)))
          + trpPw N 100315 * (Cm * trpPw N (-1782566))
          + trpPw N 100315 ^ (3 / 2 : ℝ) / Real.sqrt N
            * Real.sqrt ((Cb * trpPw N (-1025448)) * (Cm * trpPw N (-1782566)))
          + trpPw N 100315 ^ 2 / N * (Cb * trpPw N (-1025448))))
      = (N : ℝ) ^ 2 * (2 * Cβ * trpPw N (-2161125)) + CT * (((N : ℝ) * Real.sqrt (N * trpPw N 100315)
          * (Cm * trpPw N (-1782566)))
          + (N : ℝ) * (Real.sqrt (trpPw N 100315) * Real.sqrt ((Cb * trpPw N (-1025448)) * (Cm * trpPw N (-1782566)))
          + trpPw N 100315 * (Cm * trpPw N (-1782566))
          + trpPw N 100315 ^ (3 / 2 : ℝ) / Real.sqrt N
            * Real.sqrt ((Cb * trpPw N (-1025448)) * (Cm * trpPw N (-1782566)))
          + trpPw N 100315 ^ 2 / N * (Cb * trpPw N (-1025448)))) := by ring
    _ = 2 * Cβ * trpPw N (-161125) + CT * (Cm * trpPw N (-232408.5) + (Real.sqrt (Cb * Cm) * trpPw N (-353849.5)
          + Cm * trpPw N (-682251) + Real.sqrt (Cb * Cm) * trpPw N (-753534.5) + Cb * trpPw N (-824818))) := by
        rw [V0, V1, ← V2, ← V3, ← V4, ← V5]
        ring
    _ ≤ 2 * Cβ * trpPw N (-161125) + CT * ((2 * Cm + 2 * Real.sqrt (Cb * Cm) + Cb) * trpPw N (-232408)) := by
        gcongr
    _ = 2 * Cβ * trpPw N (-161125) + CT * (2 * Cm + 2 * Real.sqrt (Cb * Cm) + Cb) * trpPw N (-232408) := by
        ring

/-- **The remainder terms in exponents.** With `|D| ≤ a L^{m'} N^{100315 η}`, `W ≤ b L^{m_e}`, the three
remainder terms of `trp_rem_bound` are at most a constant times `L^{m_e+m'} N^{-421371 η}`. -/
theorem trp_rem_num {N : ℕ} (hN : 2 ≤ N) {d W SD SDc c0 c1 h : ℝ} {m' me : ℕ} (a b g k : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) (hk : 0 ≤ k)
    (hh : h = trpPw N (-260880)) (hd0 : 0 ≤ d) (hdU : d ≤ a * logScale N ^ m' * trpPw N 100315)
    (hW0 : 0 ≤ W) (hWU : W ≤ b * logScale N ^ me) (hSD0 : 0 ≤ SD) (hSD : SD ≤ d + W)
    (hSDc0 : 0 ≤ SDc) (hSDc : SDc ≤ (N : ℝ) + W)
    (hc0 : 0 ≤ c0) (hc0U : c0 ≤ g * trpPw N (-999926)) (hc1 : 0 ≤ c1) (hc1U : c1 ≤ k * trpPw N (-503762)) :
    h * h * ((N : ℝ) * c0 * SD + (d + 2) * c0 * SDc + (N : ℝ) * d * c0 * c1)
      ≤ ((a + b) * g + (a + 2) * (1 + b) * g + a * g * k) * logScale N ^ (me + m') * trpPw N (-421371) := by
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1 : (1 : ℝ) ≤ logScale N := (trp_logScale_bounds hN).1
  have hp1 : (1 : ℝ) ≤ trpPw N 100315 := by
    rw [← trpPw_zero (N := N)]; exact trpPw_le hN (by norm_num)
  have hLm : logScale N ^ m' ≤ logScale N ^ (me + m') := pow_le_pow_right₀ hL1 (Nat.le_add_left m' me)
  have hLe : logScale N ^ me ≤ logScale N ^ (me + m') := pow_le_pow_right₀ hL1 (Nat.le_add_right me m')
  have hLm1 : 1 ≤ logScale N ^ m' := one_le_pow₀ hL1
  have hLe1 : 1 ≤ logScale N ^ me := one_le_pow₀ hL1
  have hL0 : 0 ≤ logScale N ^ (me + m') := pow_nonneg (by linarith) _
  have hprod : logScale N ^ m' * logScale N ^ me = logScale N ^ (me + m') := by
    rw [← pow_add, add_comm]
  have hH : h * h = trpPw N (-521760) := by rw [hh, trpPw_mul hN]; norm_num
  have hP521 : 0 ≤ trpPw N (-521760) := (trpPw_pos hN _).le
  have hP999 : 0 ≤ trpPw N (-999926) := (trpPw_pos hN _).le
  have hP503 : 0 ≤ trpPw N (-503762) := (trpPw_pos hN _).le
  have hP100 : 0 ≤ trpPw N 100315 := (trpPw_pos hN _).le
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have e1 : trpPw N (-521760) * (N : ℝ) * trpPw N (-999926) * trpPw N 100315 = trpPw N (-421371) := by
    rw [trp_X_pow (N := N)]; simp only [trpPw_mul hN]; norm_num
  have e3 : trpPw N (-521760) * (N : ℝ) * trpPw N 100315 * trpPw N (-999926) * trpPw N (-503762)
      = trpPw N (-925133) := by
    rw [trp_X_pow (N := N)]; simp only [trpPw_mul hN]; norm_num
  have e2 : trpPw N (-521760) * trpPw N 100315 * trpPw N (-999926) * (N : ℝ) * trpPw N 0
      = trpPw N (-421371) := by
    rw [trpPw_zero, trp_X_pow (N := N)]; simp only [trpPw_mul hN]; norm_num
  -- the sum `d + W` and `d + 2`, `SDc`
  have hdW : d + W ≤ (a + b) * logScale N ^ (me + m') * trpPw N 100315 := by
    have h1 : a * logScale N ^ m' * trpPw N 100315 ≤ a * logScale N ^ (me + m') * trpPw N 100315 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLm ha) (by linarith)
    have h2 : b * logScale N ^ me ≤ b * logScale N ^ (me + m') * trpPw N 100315 := by
      have h3 : b * logScale N ^ me ≤ b * logScale N ^ (me + m') := mul_le_mul_of_nonneg_left hLe hb
      have h4 : b * logScale N ^ (me + m') ≤ b * logScale N ^ (me + m') * trpPw N 100315 :=
        le_mul_of_one_le_right (mul_nonneg hb hL0) hp1
      linarith
    nlinarith
  have hq1 : 1 ≤ logScale N ^ m' * trpPw N 100315 := one_le_mul_of_one_le_of_one_le hLm1 hp1
  have hd2 : d + 2 ≤ (a + 2) * logScale N ^ m' * trpPw N 100315 := by
    have : a * logScale N ^ m' * trpPw N 100315 + 2 ≤ (a + 2) * logScale N ^ m' * trpPw N 100315 := by
      nlinarith
    linarith
  have hSc : SDc ≤ (1 + b) * (N : ℝ) * logScale N ^ me := by
    have h1 : (N : ℝ) ≤ (N : ℝ) * logScale N ^ me := le_mul_of_one_le_right (by linarith) hLe1
    have h2 : b * logScale N ^ me ≤ b * (N : ℝ) * logScale N ^ me := by
      have : b * logScale N ^ me ≤ b * logScale N ^ me * (N : ℝ) :=
        le_mul_of_one_le_right (mul_nonneg hb (by linarith)) hx1
      linarith
    nlinarith
  -- term 1
  have T1 : trpPw N (-521760) * ((N : ℝ) * c0 * SD) ≤ ((a + b) * g) * logScale N ^ (me + m') * trpPw N (-421371) := by
    calc trpPw N (-521760) * ((N : ℝ) * c0 * SD)
        ≤ trpPw N (-521760) * ((N : ℝ) * (g * trpPw N (-999926)) * (d + W)) := by
          gcongr <;> (repeat' apply mul_nonneg) <;> first | assumption | positivity
      _ ≤ trpPw N (-521760) * ((N : ℝ) * (g * trpPw N (-999926)) * ((a + b) * logScale N ^ (me + m') * trpPw N 100315)) := by
          gcongr <;> (repeat' apply mul_nonneg) <;> first | assumption | positivity
      _ = ((a + b) * g) * logScale N ^ (me + m') * (trpPw N (-521760) * (N : ℝ) * trpPw N (-999926) * trpPw N 100315) := by
          ring
      _ = ((a + b) * g) * logScale N ^ (me + m') * trpPw N (-421371) := by rw [e1]
  -- term 2
  have T2 : trpPw N (-521760) * ((d + 2) * c0 * SDc)
      ≤ ((a + 2) * (1 + b) * g) * logScale N ^ (me + m') * trpPw N (-421371) := by
    calc trpPw N (-521760) * ((d + 2) * c0 * SDc)
        ≤ trpPw N (-521760) * (((a + 2) * logScale N ^ m' * trpPw N 100315) * (g * trpPw N (-999926))
            * ((1 + b) * (N : ℝ) * logScale N ^ me)) := by
          gcongr <;> (repeat' apply mul_nonneg) <;> first | assumption | positivity
      _ = ((a + 2) * (1 + b) * g) * logScale N ^ (me + m') *
            (trpPw N (-521760) * trpPw N 100315 * trpPw N (-999926) * (N : ℝ)) := by
          rw [← hprod]; ring
      _ = ((a + 2) * (1 + b) * g) * logScale N ^ (me + m') * trpPw N (-421371) := by
          rw [show trpPw N (-521760) * trpPw N 100315 * trpPw N (-999926) * (N : ℝ)
            = trpPw N (-521760) * (N : ℝ) * trpPw N (-999926) * trpPw N 100315 by ring, e1]
  -- term 3
  have T3 : trpPw N (-521760) * ((N : ℝ) * d * c0 * c1)
      ≤ (a * g * k) * logScale N ^ (me + m') * trpPw N (-421371) := by
    have hL : logScale N ^ m' ≤ logScale N ^ (me + m') := hLm
    calc trpPw N (-521760) * ((N : ℝ) * d * c0 * c1)
        ≤ trpPw N (-521760) * ((N : ℝ) * (a * logScale N ^ m' * trpPw N 100315) * (g * trpPw N (-999926))
            * (k * trpPw N (-503762))) := by
          gcongr <;> (repeat' apply mul_nonneg) <;> first | assumption | positivity
      _ = (a * g * k) * logScale N ^ m' * (trpPw N (-521760) * (N : ℝ) * trpPw N 100315
            * trpPw N (-999926) * trpPw N (-503762)) := by ring
      _ = (a * g * k) * logScale N ^ m' * trpPw N (-925133) := by rw [e3]
      _ ≤ (a * g * k) * logScale N ^ (me + m') * trpPw N (-925133) := by
          apply mul_le_mul_of_nonneg_right _ (trpPw_pos hN _).le
          exact mul_le_mul_of_nonneg_left hL (mul_nonneg (mul_nonneg ha hg) hk)
      _ ≤ (a * g * k) * logScale N ^ (me + m') * trpPw N (-421371) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (mul_nonneg ha hg) hk) hL0)
          exact trpPw_le hN (by norm_num)
  have hsplit : h * h * ((N : ℝ) * c0 * SD + (d + 2) * c0 * SDc + (N : ℝ) * d * c0 * c1)
      = trpPw N (-521760) * ((N : ℝ) * c0 * SD) + trpPw N (-521760) * ((d + 2) * c0 * SDc)
        + trpPw N (-521760) * ((N : ℝ) * d * c0 * c1) := by
    rw [← hH]; ring
  rw [hsplit]
  have hK : ((a + b) * g + (a + 2) * (1 + b) * g + a * g * k) * logScale N ^ (me + m') * trpPw N (-421371)
      = ((a + b) * g) * logScale N ^ (me + m') * trpPw N (-421371)
        + ((a + 2) * (1 + b) * g) * logScale N ^ (me + m') * trpPw N (-421371)
        + (a * g * k) * logScale N ^ (me + m') * trpPw N (-421371) := by ring
  rw [hK]
  linarith [T1, T2, T3]

end ChaosF.Proofs
