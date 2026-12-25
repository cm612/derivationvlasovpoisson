module

public import ChaosF.Section4.Proofs.PrcNum
public import ChaosF.Section4.Proofs.PrcInnerB

/-! # Part F, Section 4: numerical inequalities for the cells of `prc_inn_core`

Pure real inequalities used for the dyadic cells `(a, b)` = lower corners of `(pr, pu)`
(so `R = 2a`, `U = 2b` are the upper corners).  `q = charge N = 1/N`, `p = likelihoodScale N`,
`s = powScale 82800 N`.  The bad-cell conditions are written with the lower corners. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

lemma prc_charge_eq (N : ℕ) : charge N = (N : ℝ)⁻¹ := rfl

lemma prc_powScale_zero (N : ℕ) : powScale 0 N = 1 := by
  simp [powScale]

/-- `N^{-jη} N^{jη} = 1`. -/
lemma prc_powScale_inv {N : ℕ} (hN : 1 ≤ N) (j : ℤ) : powScale (-j) N * powScale j N = 1 := by
  rw [prc_powScale_mul hN, neg_add_cancel, prc_powScale_zero]

/-- `N^{jη} N^{jη} = N^{2jη}`. -/
lemma prc_powScale_sq {N : ℕ} (hN : 1 ≤ N) (j : ℤ) :
    powScale j N * powScale j N = powScale (2 * j) N := by
  rw [prc_powScale_mul hN]; congr 1; ring

lemma prc_N_pos {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)

/-- `N q = 1`. -/
lemma prc_N_charge {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) * charge N = 1 := by
  rw [prc_charge_eq, mul_inv_cancel₀ (prc_N_pos hN).ne']

/-- **max₂ cell.**  If the lower corners `a = r_lo`, `b = u_lo` of a cell are bad for `max₂`,
then the pair bound `N² h R² U⁴` with `R = 2a`, `U = 2b` is at most `64 h N^{82800η}`. -/
lemma prc_num_max2 {N : ℕ} (hN : 1 ≤ N) {h a b : ℝ} (hh : 0 ≤ h) (ha : 0 < a) (hb : 0 < b)
    (hbad : powScale (-41400) N < charge N / (a * b ^ 2)) :
    (N : ℝ) ^ 2 * (h * (2 * a) ^ 2 * (2 * b) ^ 4) ≤ 64 * (h * powScale 82800 N) := by
  have hNpos := prc_N_pos hN
  have hs : 0 < powScale 41400 N := prc_powScale_pos _ hN
  have ht : 0 < powScale (-41400) N := prc_powScale_pos _ hN
  have h1 : powScale (-41400) N * powScale 41400 N = 1 := prc_powScale_inv hN 41400
  have h2 : powScale 41400 N * powScale 41400 N = powScale 82800 N := by
    rw [prc_powScale_sq hN]; norm_num
  have hab : 0 < a * b ^ 2 := by positivity
  rw [prc_charge_eq, lt_div_iff₀ hab] at hbad
  -- `t (a b²) < N⁻¹` and `t s = 1` give `N a b² < s`
  have key : (N : ℝ) * (a * b ^ 2) < powScale 41400 N := by
    have hm : 0 < (N : ℝ) * powScale 41400 N := by positivity
    have := mul_lt_mul_of_pos_left hbad hm
    have e1 : (N : ℝ) * powScale 41400 N * (powScale (-41400) N * (a * b ^ 2)) =
        (N : ℝ) * (a * b ^ 2) := by
      calc (N : ℝ) * powScale 41400 N * (powScale (-41400) N * (a * b ^ 2))
          = (N : ℝ) * (a * b ^ 2) * (powScale (-41400) N * powScale 41400 N) := by ring
        _ = (N : ℝ) * (a * b ^ 2) := by rw [h1, mul_one]
    have e2 : (N : ℝ) * powScale 41400 N * (N : ℝ)⁻¹ = powScale 41400 N := by
      field_simp
    rw [e1, e2] at this
    exact this
  have hsq : ((N : ℝ) * (a * b ^ 2)) ^ 2 ≤ powScale 82800 N := by
    rw [← h2]
    have hnn : 0 ≤ (N : ℝ) * (a * b ^ 2) := by positivity
    nlinarith
  have e3 : (N : ℝ) ^ 2 * (h * (2 * a) ^ 2 * (2 * b) ^ 4) = 64 * h * ((N : ℝ) * (a * b ^ 2)) ^ 2 := by
    ring
  rw [e3]
  nlinarith

/-- **omega cell.**  If `Ω < h q/(a² b)` for the lower corners (`a ≥ ε/2`), then the pair bound
`N² h R² U⁴` with `R = 2a`, `U = 2b` is at most `4096 p`. -/
lemma prc_num_omega {N : ℕ} (hN : 1 ≤ N) {h ε a b : ℝ} (hh : 0 ≤ h) (hε : 0 < ε)
    (ha : ε / 2 ≤ a) (hb : 0 < b) (hbad : Omega ε h N < h * charge N / (a ^ 2 * b)) :
    (N : ℝ) ^ 2 * (h * (2 * a) ^ 2 * (2 * b) ^ 4) ≤ 4096 * likelihoodScale N := by
  have hNpos := prc_N_pos hN
  have hNq := prc_N_charge hN
  set Ω := Omega ε h N with hΩdef
  have hΩ1 : 1 ≤ Ω := by
    rw [hΩdef]; unfold Omega
    have : 0 ≤ (h ^ 5 * charge N ^ 2 / (likelihoodScale N * ε ^ 6)) ^ (1 / 4 : ℝ) :=
      Real.rpow_nonneg (by unfold likelihoodScale; positivity) _
    linarith
  have hΩpos : 0 < Ω := by linarith
  have ha0 : 0 < a := by linarith
  have hq : 0 < charge N := by rw [prc_charge_eq]; positivity
  have hp : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
  have hX : 0 < a ^ 2 * b := by positivity
  -- `Ω X < h q` with `X = a² b`
  rw [lt_div_iff₀ hX] at hbad
  -- `Y ε² Ω < 4 h q` with `Y = b`
  have ha2 : (ε / 2) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
  have hY : ε ^ 2 * b * Ω < 4 * (h * charge N) := by
    have h1 : (ε / 2) ^ 2 * b * Ω ≤ a ^ 2 * b * Ω := by
      have := mul_le_mul_of_nonneg_right ha2 (by positivity : (0 : ℝ) ≤ b * Ω)
      nlinarith
    nlinarith
  -- product bound
  have hprod : (a ^ 2 * b * Ω) * (ε ^ 2 * b * Ω) ^ 3 ≤ (h * charge N) * (4 * (h * charge N)) ^ 3 := by
    have hA : 0 ≤ a ^ 2 * b * Ω := by positivity
    have hB : 0 ≤ ε ^ 2 * b * Ω := by positivity
    calc (a ^ 2 * b * Ω) * (ε ^ 2 * b * Ω) ^ 3
        ≤ (h * charge N) * (ε ^ 2 * b * Ω) ^ 3 :=
          mul_le_mul_of_nonneg_right (by rw [mul_comm]; exact hbad.le) (by positivity)
      _ ≤ (h * charge N) * (4 * (h * charge N)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB hY.le 3) (by positivity)
  -- the 4th-power bound for Ω
  have hΩ4 := prc_Omega_pow4 ε h N (hh)
  have hΩ4' : h ^ 5 * charge N ^ 2 ≤ Ω ^ 4 * ε ^ 6 * likelihoodScale N := by
    rw [div_le_iff₀ (by unfold likelihoodScale; positivity)] at hΩ4
    nlinarith [hΩ4]
  -- assemble
  have hkey : (N : ℝ) ^ 2 * (h * (2 * a) ^ 2 * (2 * b) ^ 4) * (Ω ^ 4 * ε ^ 6) ≤
      4096 * likelihoodScale N * (Ω ^ 4 * ε ^ 6) := by
    have e1 : (N : ℝ) ^ 2 * (h * (2 * a) ^ 2 * (2 * b) ^ 4) * (Ω ^ 4 * ε ^ 6) =
        64 * (N : ℝ) ^ 2 * h * ((a ^ 2 * b * Ω) * (ε ^ 2 * b * Ω) ^ 3) := by ring
    have e2 : (h * charge N) * (4 * (h * charge N)) ^ 3 = 64 * h ^ 4 * charge N ^ 4 := by ring
    have e3 : (N : ℝ) ^ 2 * charge N ^ 4 = charge N ^ 2 := by
      have : (N : ℝ) ^ 2 * charge N ^ 4 = ((N : ℝ) * charge N) ^ 2 * charge N ^ 2 := by ring
      rw [this, hNq]; ring
    rw [e1]
    have h64 : 0 ≤ 64 * (N : ℝ) ^ 2 * h := by positivity
    calc 64 * (N : ℝ) ^ 2 * h * ((a ^ 2 * b * Ω) * (ε ^ 2 * b * Ω) ^ 3)
        ≤ 64 * (N : ℝ) ^ 2 * h * ((h * charge N) * (4 * (h * charge N)) ^ 3) :=
          mul_le_mul_of_nonneg_left hprod h64
      _ = 4096 * (h ^ 5 * charge N ^ 2) := by
          rw [e2]
          have : 64 * (N : ℝ) ^ 2 * h * (64 * h ^ 4 * charge N ^ 4) =
              4096 * h ^ 5 * ((N : ℝ) ^ 2 * charge N ^ 4) := by ring
          rw [this, e3]; ring
      _ ≤ 4096 * (Ω ^ 4 * ε ^ 6 * likelihoodScale N) := by linarith
      _ = 4096 * likelihoodScale N * (Ω ^ 4 * ε ^ 6) := by ring
  exact le_of_mul_le_mul_right hkey (by positivity)

/-- **max₃ cell.**  With lower corners `ae = r_e`, `be = u_e`, `af = r_f`, `bf = u_f` (and `be, bf ≤ 2L²`),
bad for `max₃` gives `N³ (h R_e² U_e⁴)(h R_f² U_f⁴) ≤ 2^18 L^12 p`, provided `N h⁴ s ≤ p`. -/
lemma prc_num_max3 {N : ℕ} (hN : 1 ≤ N) {h L ae be af bf : ℝ}
    (hae : 0 < ae) (hbe : 0 < be) (haf : 0 < af) (hbf : 0 < bf)
    (hbeL : be ≤ 2 * L ^ 2) (hbfL : bf ≤ 2 * L ^ 2)
    (hI : (N : ℝ) * h ^ 4 * powScale 82800 N ≤ likelihoodScale N)
    (hbad : powScale (-41400) N < h * charge N / (ae * af * bf)) :
    (N : ℝ) ^ 3 * ((h * (2 * ae) ^ 2 * (2 * be) ^ 4) * (h * (2 * af) ^ 2 * (2 * bf) ^ 4)) ≤
      2 ^ 18 * L ^ 12 * likelihoodScale N := by
  have hNpos := prc_N_pos hN
  have hNq := prc_N_charge hN
  have hs : 0 < powScale 41400 N := prc_powScale_pos _ hN
  have h1 : powScale (-41400) N * powScale 41400 N = 1 := prc_powScale_inv hN 41400
  have h2 : powScale 41400 N * powScale 41400 N = powScale 82800 N := by
    rw [prc_powScale_sq hN]; norm_num
  have hpr : 0 < ae * af * bf := by positivity
  rw [lt_div_iff₀ hpr] at hbad
  -- `ae af bf < h q s'`
  have k1 : ae * af * bf < h * charge N * powScale 41400 N := by
    have hm := mul_lt_mul_of_pos_right hbad hs
    have e : powScale (-41400) N * (ae * af * bf) * powScale 41400 N = ae * af * bf := by
      calc powScale (-41400) N * (ae * af * bf) * powScale 41400 N
          = (ae * af * bf) * (powScale (-41400) N * powScale 41400 N) := by ring
        _ = ae * af * bf := by rw [h1, mul_one]
    rw [e] at hm
    exact hm
  have k2 : (ae * af * bf) ^ 2 ≤ h ^ 2 * charge N ^ 2 * powScale 82800 N := by
    rw [← h2]
    have hnn : 0 ≤ ae * af * bf := hpr.le
    have : (ae * af * bf) ^ 2 ≤ (h * charge N * powScale 41400 N) ^ 2 :=
      pow_le_pow_left₀ hpr.le k1.le 2
    calc (ae * af * bf) ^ 2 ≤ (h * charge N * powScale 41400 N) ^ 2 := this
      _ = h ^ 2 * charge N ^ 2 * (powScale 41400 N * powScale 41400 N) := by ring
  -- the bound
  have hbe4 : be ^ 4 * bf ^ 2 ≤ (2 * L ^ 2) ^ 4 * (2 * L ^ 2) ^ 2 := by
    have a1 : be ^ 4 ≤ (2 * L ^ 2) ^ 4 := pow_le_pow_left₀ hbe.le hbeL 4
    have a2 : bf ^ 2 ≤ (2 * L ^ 2) ^ 2 := pow_le_pow_left₀ hbf.le hbfL 2
    exact mul_le_mul a1 a2 (by positivity) (by positivity)
  have hX : (N : ℝ) ^ 3 * ((h * (2 * ae) ^ 2 * (2 * be) ^ 4) * (h * (2 * af) ^ 2 * (2 * bf) ^ 4)) =
      2 ^ 12 * (N : ℝ) ^ 3 * h ^ 2 * ((ae * af * bf) ^ 2 * (be ^ 4 * bf ^ 2)) := by ring
  rw [hX]
  have hN3 : (N : ℝ) ^ 3 * charge N ^ 2 = N := by
    have : (N : ℝ) ^ 3 * charge N ^ 2 = ((N : ℝ) * charge N) ^ 2 * N := by ring
    rw [this, hNq]; ring
  have hsP : 0 ≤ powScale 82800 N := (prc_powScale_pos _ hN).le
  have hpos : 0 ≤ 2 ^ 12 * (N : ℝ) ^ 3 * h ^ 2 := by positivity
  calc 2 ^ 12 * (N : ℝ) ^ 3 * h ^ 2 * ((ae * af * bf) ^ 2 * (be ^ 4 * bf ^ 2))
      ≤ 2 ^ 12 * (N : ℝ) ^ 3 * h ^ 2 * ((h ^ 2 * charge N ^ 2 * powScale 82800 N) *
          (be ^ 4 * bf ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hpos
        exact mul_le_mul_of_nonneg_right k2 (by positivity)
    _ = 2 ^ 12 * ((N : ℝ) ^ 3 * charge N ^ 2) * h ^ 4 * powScale 82800 N * (be ^ 4 * bf ^ 2) := by
        ring
    _ = 2 ^ 12 * (N : ℝ) * h ^ 4 * powScale 82800 N * (be ^ 4 * bf ^ 2) := by rw [hN3]
    _ ≤ 2 ^ 12 * (N : ℝ) * h ^ 4 * powScale 82800 N * ((2 * L ^ 2) ^ 4 * (2 * L ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hbe4 (by positivity)
    _ = 2 ^ 18 * L ^ 12 * ((N : ℝ) * h ^ 4 * powScale 82800 N) := by ring
    _ ≤ 2 ^ 18 * L ^ 12 * likelihoodScale N := mul_le_mul_of_nonneg_left hI (by positivity)

/-- The triple weight `W = h q²/(r_e² u_e r_f u_f)` at the lower corners (`ae = r_e`, `be = u_e`,
`af = r_f`, `bf = u_f`). -/
noncomputable def prcW (N : ℕ) (h ae be af bf : ℝ) : ℝ := h * charge N ^ 2 / (ae ^ 2 * be * af * bf)

/-- The covering size `X = N³ (h R_e² U_e⁴)(h R_f² U_f⁴)` at `R = 2a`, `U = 2b`. -/
noncomputable def prcX (N : ℕ) (h ae be af bf : ℝ) : ℝ :=
  (N : ℝ) ^ 3 * ((h * (2 * ae) ^ 2 * (2 * be) ^ 4) * (h * (2 * af) ^ 2 * (2 * bf) ^ 4))

/-- `X · W = 2^{12} N³ h³ q² u_e³ r_f u_f³` (the algebraic identity behind both sum₂ bounds). -/
lemma prc_X_mul_W {N : ℕ} {h ae be af bf : ℝ} (hae : 0 < ae) (hbe : 0 < be) (haf : 0 < af)
    (hbf : 0 < bf) :
    prcX N h ae be af bf * prcW N h ae be af bf =
      2 ^ 12 * (N : ℝ) ^ 3 * h ^ 3 * charge N ^ 2 * (be ^ 3 * af * bf ^ 3) := by
  unfold prcX prcW
  field_simp

/-- **sum₂, good cells.** `X · W ≤ 2^18 L^12 N h³ d♭` when `r_f ≤ d♭` and `u_e, u_f ≤ 2L²`. -/
lemma prc_num_s2_good {N : ℕ} (hN : 1 ≤ N) {h L ae be af bf dF : ℝ}
    (hae : 0 < ae) (hbe : 0 < be) (haf : 0 < af) (hbf : 0 < bf) (hafd : af ≤ dF)
    (hbeL : be ≤ 2 * L ^ 2) (hbfL : bf ≤ 2 * L ^ 2) (hh : 0 ≤ h) :
    prcX N h ae be af bf * prcW N h ae be af bf ≤ 2 ^ 18 * L ^ 12 * ((N : ℝ) * h ^ 3 * dF) := by
  rw [prc_X_mul_W hae hbe haf hbf]
  have hNq := prc_N_charge hN
  have hN3 : (N : ℝ) ^ 3 * charge N ^ 2 = N := by
    have : (N : ℝ) ^ 3 * charge N ^ 2 = ((N : ℝ) * charge N) ^ 2 * N := by ring
    rw [this, hNq]; ring
  have hb3 : be ^ 3 * bf ^ 3 ≤ (2 * L ^ 2) ^ 3 * (2 * L ^ 2) ^ 3 := by
    have a1 : be ^ 3 ≤ (2 * L ^ 2) ^ 3 := pow_le_pow_left₀ hbe.le hbeL 3
    have a2 : bf ^ 3 ≤ (2 * L ^ 2) ^ 3 := pow_le_pow_left₀ hbf.le hbfL 3
    exact mul_le_mul a1 a2 (by positivity) (by positivity)
  have hh3 : 0 ≤ h ^ 3 := pow_nonneg hh 3
  calc 2 ^ 12 * (N : ℝ) ^ 3 * h ^ 3 * charge N ^ 2 * (be ^ 3 * af * bf ^ 3)
      = 2 ^ 12 * ((N : ℝ) ^ 3 * charge N ^ 2) * h ^ 3 * (af * (be ^ 3 * bf ^ 3)) := by ring
    _ = 2 ^ 12 * (N : ℝ) * h ^ 3 * (af * (be ^ 3 * bf ^ 3)) := by rw [hN3]
    _ ≤ 2 ^ 12 * (N : ℝ) * h ^ 3 * (dF * ((2 * L ^ 2) ^ 3 * (2 * L ^ 2) ^ 3)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hafd hb3 (by positivity) (haf.trans_le hafd).le
    _ = 2 ^ 18 * L ^ 12 * ((N : ℝ) * h ^ 3 * dF) := by ring

/-- **sum₂, bad cells.** If `N h³ d♭/p < W` (the cell is bad for `sum₂`) then `X ≤ 2^18 L^12 p`. -/
lemma prc_num_s2_big {N : ℕ} (hN : 1 ≤ N) {h L ae be af bf dF : ℝ} (hh : 0 < h)
    (hae : 0 < ae) (hbe : 0 < be) (haf : 0 < af) (hbf : 0 < bf) (hafd : af ≤ dF)
    (hbeL : be ≤ 2 * L ^ 2) (hbfL : bf ≤ 2 * L ^ 2)
    (hbad : (N : ℝ) * h ^ 3 * dF / likelihoodScale N < prcW N h ae be af bf) :
    prcX N h ae be af bf ≤ 2 ^ 18 * L ^ 12 * likelihoodScale N := by
  have hNpos := prc_N_pos hN
  have hNq := prc_N_charge hN
  have hp : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
  have hdF : 0 < dF := haf.trans_le hafd
  have hT : 0 < ae ^ 2 * be * af * bf := by positivity
  have hN3 : (N : ℝ) ^ 3 * charge N ^ 2 = N := by
    have : (N : ℝ) ^ 3 * charge N ^ 2 = ((N : ℝ) * charge N) ^ 2 * N := by ring
    rw [this, hNq]; ring
  -- `N h³ dF/p · T < h q²`
  unfold prcW at hbad
  rw [lt_div_iff₀ hT] at hbad
  set X := prcX N h ae be af bf with hXdef
  set K : ℝ := 2 ^ 12 * (N : ℝ) ^ 3 * h ^ 2 * (be ^ 3 * af * bf ^ 3) with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hXK : X = K * (ae ^ 2 * be * af * bf) := by
    rw [hXdef, prcX, hKdef]; ring
  -- multiply the bad inequality by `K p`
  have k1 : X * ((N : ℝ) * h ^ 3 * dF) < 2 ^ 12 * (N : ℝ) * h ^ 3 * likelihoodScale N *
      (be ^ 3 * af * bf ^ 3) := by
    have hm := mul_lt_mul_of_pos_left hbad (mul_pos (show (0 : ℝ) < K from ?_) hp)
    · have e1 : K * likelihoodScale N * ((N : ℝ) * h ^ 3 * dF / likelihoodScale N *
          (ae ^ 2 * be * af * bf)) = X * ((N : ℝ) * h ^ 3 * dF) := by
        rw [hXK]; field_simp
      have e2 : K * likelihoodScale N * (h * charge N ^ 2) =
          2 ^ 12 * ((N : ℝ) ^ 3 * charge N ^ 2) * h ^ 3 * likelihoodScale N * (be ^ 3 * af * bf ^ 3) := by
        rw [hKdef]; ring
      rw [e1, e2, hN3] at hm
      linarith
    · rw [hKdef]; positivity
  -- divide by `N h³`
  have k2 : X * dF < 2 ^ 12 * likelihoodScale N * (be ^ 3 * af * bf ^ 3) := by
    have hNh : 0 < (N : ℝ) * h ^ 3 := by positivity
    have := k1
    have e : X * dF * ((N : ℝ) * h ^ 3) = X * ((N : ℝ) * h ^ 3 * dF) := by ring
    have e' : 2 ^ 12 * likelihoodScale N * (be ^ 3 * af * bf ^ 3) * ((N : ℝ) * h ^ 3) =
        2 ^ 12 * (N : ℝ) * h ^ 3 * likelihoodScale N * (be ^ 3 * af * bf ^ 3) := by ring
    have : X * dF * ((N : ℝ) * h ^ 3) < 2 ^ 12 * likelihoodScale N * (be ^ 3 * af * bf ^ 3) *
        ((N : ℝ) * h ^ 3) := by rw [e, e']; exact k1
    exact lt_of_mul_lt_mul_right this hNh.le
  -- `af ≤ dF` and `be, bf ≤ 2L²`
  have hb3 : be ^ 3 * bf ^ 3 ≤ (2 * L ^ 2) ^ 3 * (2 * L ^ 2) ^ 3 := by
    have a1 : be ^ 3 ≤ (2 * L ^ 2) ^ 3 := pow_le_pow_left₀ hbe.le hbeL 3
    have a2 : bf ^ 3 ≤ (2 * L ^ 2) ^ 3 := pow_le_pow_left₀ hbf.le hbfL 3
    exact mul_le_mul a1 a2 (by positivity) (by positivity)
  have k3 : be ^ 3 * af * bf ^ 3 ≤ dF * ((2 * L ^ 2) ^ 3 * (2 * L ^ 2) ^ 3) := by
    have : be ^ 3 * af * bf ^ 3 = af * (be ^ 3 * bf ^ 3) := by ring
    rw [this]
    exact mul_le_mul hafd hb3 (by positivity) hdF.le
  have k4 : X * dF ≤ 2 ^ 18 * L ^ 12 * likelihoodScale N * dF := by
    have : 2 ^ 12 * likelihoodScale N * (be ^ 3 * af * bf ^ 3) ≤
        2 ^ 12 * likelihoodScale N * (dF * ((2 * L ^ 2) ^ 3 * (2 * L ^ 2) ^ 3)) :=
      mul_le_mul_of_nonneg_left k3 (by positivity)
    have e : (2 : ℝ) ^ 12 * likelihoodScale N * (dF * ((2 * L ^ 2) ^ 3 * (2 * L ^ 2) ^ 3)) =
        2 ^ 18 * L ^ 12 * likelihoodScale N * dF := by ring
    rw [e] at this
    linarith
  exact le_of_mul_le_mul_right k4 hdF

end ChaosF.Proofs
