module

public import RieszChaos.ProofsB.S5.SharpScale.SharpM1Unweighted
public import RieszChaos.ProofsB.S5.SharpScale.SharpSoftRemainderMoments

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
/-! ## `row_background` compatibility: the soft additive term is `O(N^{-1})` -/

private lemma allRBadExp_le_two (row : ScalesRow) (hrow : IsSignScaleRow row) :
    allRBadExp row ≤ 2 := by
  rcases hrow with rfl | rfl <;>
    norm_num [allRBadExp, scalesRowSubcritical, scalesRowCoulomb]

private lemma cube_mul_rpow_neg99_le_rpow_neg1 {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ 3 * (N : ℝ) ^ (-99 : ℝ) ≤ (N : ℝ) ^ (-1 : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hN))
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcube : (N : ℝ) ^ 3 = (N : ℝ) ^ (3 : ℝ) :=
    (Real.rpow_natCast (N : ℝ) 3).symm
  rw [hcube, ← Real.rpow_add hNpos]
  have hEq : (3 : ℝ) + (-99 : ℝ) = (-96 : ℝ) := by norm_num
  rw [hEq]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)

/-- The soft additive background term has unconditional integral
`O(C2 N^{-1})` for the general sharp remainder.  This is the exact
`row_background` shape needed to add the propagated remainder to the
tested-row source. -/
theorem sharpSoftRemainder_integral_general_Ninv
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {n : ℕ}
    (hα : IsRieszExponent α) (hα2 : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hn : 2 ≤ n)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C2 : ℝ, 0 ≤ C2 → ∃ Cst : ℝ, 0 ≤ Cst ∧
      ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N),
        Integrable (fun Z : Config N =>
          sharpSoftRemainder α (row := row) flow s (n := n) i j
            (fun p => sharpRemainderGeneral row N C2 Z p) Z)
          (productLaw f s N) ∧
        (∫ Z : Config N,
          sharpSoftRemainder α (row := row) flow s (n := n) i j
            (fun p => sharpRemainderGeneral row N C2 Z p) Z
          ∂(productLaw f s N)) ≤
          Cst * C2 * (N : ℝ) ^ (-1 : ℝ) := by
  intro C2 hC2
  obtain ⟨C1, hC10, hev⟩ :=
    sharpPropRemainder_rowMean_unconditional_general hα hα2 hbase hχ hframe hrow hs hn hexp C2 hC2
  let Cst : ℝ := 130 * C1
  have hCst0 : 0 ≤ Cst := mul_nonneg (by norm_num) hC10
  refine ⟨Cst, hCst0, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with N hNok hN
  intro i j
  let R : Config N → Fin N → ℝ := fun Z p => sharpRemainderGeneral row N C2 Z p
  have hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p) :=
    fun p => measurable_sharpRemainderGeneral row C2 p
  have hRnn : ∀ Z : Config N, ∀ p ∈ predictionIndexSet i j, 0 ≤ R Z p :=
    fun Z p _ => sharpRemainderGeneral_nonneg hC2 Z p
  have hsoft_int : Integrable (fun Z : Config N =>
      sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z)
      (productLaw f s N) :=
    sharpSoftRemainder_general_integrable (χ := χ) (row := row) hbase hframe hrow hN hn hs hC2
  have hmean_int : Integrable (fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z)
      (productLaw f s N) :=
    sharpPropRemainderMean_general_integrable (row := row) hbase hframe hrow hN hn hs hC2
  have hineq := integral_sharpSoftRemainder_le_mul_mean (row := row) hframe hrow hN hs
    R hRmeas hRnn hmean_int
  let coeff : ℝ := 65 * (N : ℝ) * (signH row N) ^ 2 *
    (1 + (signB row N) ^ (-3 + (row.d : ℝ)))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hHnn : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hcoeff0 : 0 ≤ coeff := by
    dsimp [coeff]
    have hBpow_nn : 0 ≤ (signB row N) ^ (-3 + (row.d : ℝ)) :=
      Real.rpow_nonneg (signB_pos' row hN).le _
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N))
      (sq_nonneg _)) (by linarith)
  have hcoeff_le : coeff ≤ 130 * (N : ℝ) ^ 3 := by
    have hsq := signH_sq_mul_le_rpow row hrow hN
    have hE2 := allRBadExp_le_two row hrow
    have hpow_le : (N : ℝ) ^ (allRBadExp row) ≤ (N : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1r hE2
    have hpow2 : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ 2 :=
      Real.rpow_natCast (N : ℝ) 2
    have hsq2 : (signH row N) ^ 2 *
        (1 + (signB row N) ^ (-3 + (row.d : ℝ))) ≤
        2 * (N : ℝ) ^ 2 := by
      calc (signH row N) ^ 2 *
            (1 + (signB row N) ^ (-3 + (row.d : ℝ)))
          ≤ 2 * (N : ℝ) ^ (allRBadExp row) := hsq
        _ ≤ 2 * (N : ℝ) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        _ = 2 * (N : ℝ) ^ 2 := by rw [hpow2]
    dsimp [coeff]
    calc 65 * (N : ℝ) * (signH row N) ^ 2 *
          (1 + (signB row N) ^ (-3 + (row.d : ℝ)))
        = 65 * (N : ℝ) * ((signH row N) ^ 2 *
            (1 + (signB row N) ^ (-3 + (row.d : ℝ)))) := by ring
      _ ≤ 65 * (N : ℝ) * (2 * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2
            (mul_nonneg (by norm_num) (Nat.cast_nonneg N))
      _ = 130 * (N : ℝ) ^ 3 := by ring
  have hmain : (∫ Z : Config N,
        sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z
        ∂(productLaw f s N)) ≤
      C1 * C2 * ((130 * (N : ℝ) ^ 3) * (N : ℝ) ^ (-99 : ℝ)) := by
    calc (∫ Z : Config N,
          sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z
          ∂(productLaw f s N))
        ≤ coeff * (∫ Z : Config N,
            sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z
            ∂(productLaw f s N)) := hineq
      _ ≤ coeff * (C1 * C2 * (N : ℝ) ^ (-99 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hNok i j) hcoeff0
      _ = C1 * C2 * (coeff * (N : ℝ) ^ (-99 : ℝ)) := by ring
      _ ≤ C1 * C2 * ((130 * (N : ℝ) ^ 3) * (N : ℝ) ^ (-99 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC10 hC2)
          exact mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_nonneg hNpos.le _)
  refine ⟨hsoft_int, ?_⟩
  calc (∫ Z : Config N,
        sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z
        ∂(productLaw f s N))
      ≤ C1 * C2 * ((130 * (N : ℝ) ^ 3) * (N : ℝ) ^ (-99 : ℝ)) := hmain
    _ ≤ C1 * C2 * (130 * (N : ℝ) ^ (-1 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC10 hC2)
        have h := cube_mul_rpow_neg99_le_rpow_neg1 hN
        nlinarith [mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 130)]
    _ = Cst * C2 * (N : ℝ) ^ (-1 : ℝ) := by dsimp [Cst]; ring

/-- The soft additive background term has unconditional integral
`O(C2 N^{-1})` for the `s > 0` sharp remainder. -/
theorem sharpSoftRemainder_integral_time_Ninv
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {n : ℕ}
    (hα : IsRieszExponent α) (hα2 : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hn : 2 ≤ n)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100) :
    ∀ C2 : ℝ, 0 ≤ C2 → ∃ Cst : ℝ, 0 ≤ Cst ∧
      ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N),
        Integrable (fun Z : Config N =>
          sharpSoftRemainder α (row := row) flow s (n := n) i j
            (fun p => sharpRemainderTime row N C2 Z p) Z)
          (productLaw f s N) ∧
        (∫ Z : Config N,
          sharpSoftRemainder α (row := row) flow s (n := n) i j
            (fun p => sharpRemainderTime row N C2 Z p) Z
          ∂(productLaw f s N)) ≤
          Cst * C2 * (N : ℝ) ^ (-1 : ℝ) := by
  intro C2 hC2
  obtain ⟨C1, hC10, hev⟩ :=
    sharpPropRemainder_rowMean_unconditional_time hα hα2 hbase hχ hframe hrow hs hn hexp C2 hC2
  let Cst : ℝ := 130 * C1
  have hCst0 : 0 ≤ Cst := mul_nonneg (by norm_num) hC10
  refine ⟨Cst, hCst0, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with N hNok hN
  intro i j
  let R : Config N → Fin N → ℝ := fun Z p => sharpRemainderTime row N C2 Z p
  have hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p) :=
    fun p => measurable_sharpRemainderTime row C2 p
  have hRnn : ∀ Z : Config N, ∀ p ∈ predictionIndexSet i j, 0 ≤ R Z p :=
    fun Z p _ => sharpRemainderTime_nonneg hC2 Z p
  have hsoft_int : Integrable (fun Z : Config N =>
      sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z)
      (productLaw f s N) :=
    sharpSoftRemainder_time_integrable (χ := χ) (row := row) hbase hframe hrow hN hn hs hC2
  have hmean_int : Integrable (fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z)
      (productLaw f s N) :=
    sharpPropRemainderMean_time_integrable (row := row) hbase hframe hrow hN hn hs hC2
  have hineq := integral_sharpSoftRemainder_le_mul_mean (row := row) hframe hrow hN hs
    R hRmeas hRnn hmean_int
  let coeff : ℝ := 65 * (N : ℝ) * (signH row N) ^ 2 *
    (1 + (signB row N) ^ (-3 + (row.d : ℝ)))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hHnn : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hHle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hcoeff0 : 0 ≤ coeff := by
    dsimp [coeff]
    have hBpow_nn : 0 ≤ (signB row N) ^ (-3 + (row.d : ℝ)) :=
      Real.rpow_nonneg (signB_pos' row hN).le _
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N))
      (sq_nonneg _)) (by linarith)
  have hcoeff_s_nn : 0 ≤ coeff * signH row N := mul_nonneg hcoeff0 hHnn
  have hcoeff_le : coeff ≤ 130 * (N : ℝ) ^ 3 := by
    have hsq := signH_sq_mul_le_rpow row hrow hN
    have hE2 := allRBadExp_le_two row hrow
    have hpow_le : (N : ℝ) ^ (allRBadExp row) ≤ (N : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1r hE2
    have hpow2 : (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ 2 :=
      Real.rpow_natCast (N : ℝ) 2
    have hsq2 : (signH row N) ^ 2 *
        (1 + (signB row N) ^ (-3 + (row.d : ℝ))) ≤
        2 * (N : ℝ) ^ 2 := by
      calc (signH row N) ^ 2 *
            (1 + (signB row N) ^ (-3 + (row.d : ℝ)))
          ≤ 2 * (N : ℝ) ^ (allRBadExp row) := hsq
        _ ≤ 2 * (N : ℝ) ^ (2 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow_le (by norm_num)
        _ = 2 * (N : ℝ) ^ 2 := by rw [hpow2]
    dsimp [coeff]
    calc 65 * (N : ℝ) * (signH row N) ^ 2 *
          (1 + (signB row N) ^ (-3 + (row.d : ℝ)))
        = 65 * (N : ℝ) * ((signH row N) ^ 2 *
            (1 + (signB row N) ^ (-3 + (row.d : ℝ)))) := by ring
      _ ≤ 65 * (N : ℝ) * (2 * (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2
            (mul_nonneg (by norm_num) (Nat.cast_nonneg N))
      _ = 130 * (N : ℝ) ^ 3 := by ring
  have hcoeff_sign_le : coeff * signH row N ≤ 130 * (N : ℝ) ^ 3 := by
    have hcube_le : (signH row N) ^ 2 * signH row N ≤ (signH row N) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hHle (sq_nonneg (signH row N))
      simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using this
    have hfactor_nonneg : 0 ≤ 65 * (N : ℝ) *
        (1 + (signB row N) ^ (-3 + (row.d : ℝ))) := by
      have hBpow_nn : 0 ≤ (signB row N) ^ (-3 + (row.d : ℝ)) :=
        Real.rpow_nonneg (signB_pos' row hN).le _
      exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) (by linarith)
    have hle1 : coeff * signH row N ≤ coeff := by
      dsimp [coeff]
      have h := mul_le_mul_of_nonneg_left hcube_le hfactor_nonneg
      nlinarith
    exact le_trans hle1 hcoeff_le
  have hmain : (∫ Z : Config N,
        sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z
        ∂(productLaw f s N)) ≤
      C1 * C2 * ((130 * (N : ℝ) ^ 3) * (N : ℝ) ^ (-99 : ℝ)) := by
    calc (∫ Z : Config N,
          sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z
          ∂(productLaw f s N))
        ≤ coeff * (∫ Z : Config N,
            sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z
            ∂(productLaw f s N)) := hineq
      _ ≤ coeff * (C1 * C2 * signH row N * (N : ℝ) ^ (-99 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hNok i j) hcoeff0
      _ = C1 * C2 * ((coeff * signH row N) * (N : ℝ) ^ (-99 : ℝ)) := by ring
      _ ≤ C1 * C2 * ((130 * (N : ℝ) ^ 3) * (N : ℝ) ^ (-99 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC10 hC2)
          exact mul_le_mul_of_nonneg_right hcoeff_sign_le (Real.rpow_nonneg hNpos.le _)
  refine ⟨hsoft_int, ?_⟩
  calc (∫ Z : Config N,
        sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z
        ∂(productLaw f s N))
      ≤ C1 * C2 * ((130 * (N : ℝ) ^ 3) * (N : ℝ) ^ (-99 : ℝ)) := hmain
    _ ≤ C1 * C2 * (130 * (N : ℝ) ^ (-1 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC10 hC2)
        have h := cube_mul_rpow_neg99_le_rpow_neg1 hN
        nlinarith [mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 130)]
    _ = Cst * C2 * (N : ℝ) ^ (-1 : ℝ) := by dsimp [Cst]; ring

end RieszChaos.ProofsB.S5Additive
