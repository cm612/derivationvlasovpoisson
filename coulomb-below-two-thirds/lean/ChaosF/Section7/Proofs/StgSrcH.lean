module

public import ChaosF.Section7.Proofs.StgBudget
public import ChaosF.Section7.Proofs.StgSrcH2

/-! # Source clause, part H: the scale budget (prefix `sts_`)

`sts_budget` (V1): with `scH ≤ h`, `z ∈ [N^{-739/1000}, ρ]` and `Y ≤ C L^m τ sqrt(h/p)`, the three terms
of one class (`N τ⁴ z h`, `p q/z`, `p N τ² Y² z`), multiplied by `C L^m`, are at most `N^{-c'} p h`.
`sts_small` (V1'): `8 Λ L sqrt(h/p) ≤ τ` for large `N` (`Λ = C L^m`, `0 ≤ h ≤ sch1 N`).
The hypothesis `h ≤ 1` of the first version was false (at `h = 1`, `sqrt(1/p) = N^{-0.05} ≫ τ = N^{-0.10}`);
`h ≤ sch1 N` covers both values `scH N` and `sch1 N` of `L.I.h`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set

/-- **V1, budget** (`sts_budget`). The constant is `c' = 1/100000`. -/
theorem sts_budget (C : ℝ) (m : ℕ) : ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (h z Y : ℝ), N₀ ≤ N →
    scH N ≤ h → (N : ℝ) ^ (-(739 / 1000 : ℝ)) ≤ z → z ≤ scRho N → 0 ≤ Y →
    Y ≤ C * logScale N ^ m * scTau N * Real.sqrt (h / likelihoodScale N) →
    C * logScale N ^ m * ((N : ℝ) * scTau N ^ 4 * z * h + likelihoodScale N * (charge N / z) +
      likelihoodScale N * ((N : ℝ) * scTau N ^ 2 * Y ^ 2 * z)) ≤
      (N : ℝ) ^ (-c') * (likelihoodScale N * h) := by
  refine ⟨1 / 100000, by norm_num, ?_⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (sts_budget_good C m)
  refine ⟨N₀, fun N h z Y hN hHh hz hzr hY0 hY => ?_⟩
  obtain ⟨hL1, hx2, h2K, h2⟩ := hN₀ N hN
  have hx0 : (0:ℝ) < N := by linarith
  have hx1 : (1:ℝ) ≤ N := by linarith
  have hL0 : 0 ≤ logScale N := by linarith
  have hτ : scTau N = (N:ℝ) ^ ((-100194:ℝ) * eta) := stg_scTau_eq N
  have hp : likelihoodScale N = (N:ℝ) ^ ((100315:ℝ) * eta) := stg_p_eq N
  have hq : charge N = (N:ℝ) ^ (-1:ℝ) := stg_charge_eq N
  have hρ : scRho N = (N:ℝ) ^ ((-565751:ℝ) * eta) := by rw [scRho, stg_powScale_eq]; norm_num
  have hH : scH N = (N:ℝ) ^ ((-260880:ℝ) * eta) := stg_scH_eq N
  have hτ0 : 0 < scTau N := by rw [hτ]; positivity
  have hp0 : 0 < likelihoodScale N := by rw [hp]; positivity
  have hH0 : 0 < scH N := by rw [hH]; positivity
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hh0 : 0 < h := lt_of_lt_of_le hH0 hHh
  have hzr' : z ≤ (N:ℝ) ^ ((-565751:ℝ) * eta) := hρ ▸ hzr
  have hHh' : (N:ℝ) ^ ((-260880:ℝ) * eta) ≤ h := hH ▸ hHh
  have hK1 : 1 ≤ (|C| + 1) * logScale N ^ m :=
    one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg C]) (one_le_pow₀ (by linarith))
  set K := (|C| + 1) * logScale N ^ m with hK
  have hKK : K ≤ K ^ 3 := by
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * K ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hK1) (by linarith)
      _ = K ^ 3 := by ring
  have hK0 : 0 ≤ K := by linarith
  have hK_le : K ≤ (N:ℝ) ^ (1 / 100000 : ℝ) := by
    have : 0 ≤ K ^ 3 := pow_nonneg hK0 3
    linarith
  have hCL : C * logScale N ^ m ≤ K := by
    rw [hK]; nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hL0 m), pow_nonneg hL0 m]
  have hs0 : 0 ≤ Real.sqrt (h / likelihoodScale N) := Real.sqrt_nonneg _
  have hYK : Y ≤ K * scTau N * Real.sqrt (h / likelihoodScale N) :=
    hY.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL hτ0.le) hs0)
  have hsq : Real.sqrt (h / likelihoodScale N) ^ 2 = h / likelihoodScale N :=
    Real.sq_sqrt (div_nonneg hh0.le hp0.le)
  have hpne : likelihoodScale N ≠ 0 := hp0.ne'
  have hC2 : likelihoodScale N * ((N:ℝ) * scTau N ^ 2 * Y ^ 2 * z) ≤
      K ^ 2 * ((N:ℝ) * scTau N ^ 4 * z * h) := by
    have hY2 : Y ^ 2 ≤ (K * scTau N * Real.sqrt (h / likelihoodScale N)) ^ 2 := by
      exact pow_le_pow_left₀ hY0 hYK 2
    have e : likelihoodScale N * ((N:ℝ) * scTau N ^ 2 *
        (K * scTau N * Real.sqrt (h / likelihoodScale N)) ^ 2 * z) =
        K ^ 2 * ((N:ℝ) * scTau N ^ 4 * z * h) := by
      rw [mul_pow, mul_pow, hsq]; field_simp
    calc likelihoodScale N * ((N:ℝ) * scTau N ^ 2 * Y ^ 2 * z)
        ≤ likelihoodScale N * ((N:ℝ) * scTau N ^ 2 *
            (K * scTau N * Real.sqrt (h / likelihoodScale N)) ^ 2 * z) := by
          apply mul_le_mul_of_nonneg_left _ hp0.le
          apply mul_le_mul_of_nonneg_right _ hz0.le
          exact mul_le_mul_of_nonneg_left hY2 (by positivity)
      _ = K ^ 2 * ((N:ℝ) * scTau N ^ 4 * z * h) := e
  have hA0 : 0 ≤ (N:ℝ) * scTau N ^ 4 * z * h :=
    mul_nonneg (mul_nonneg (mul_nonneg hx0.le (by positivity)) hz0.le) hh0.le
  have hB0 : 0 ≤ likelihoodScale N * (charge N / z) :=
    mul_nonneg hp0.le (div_nonneg (by rw [hq]; positivity) hz0.le)
  have hC0 : 0 ≤ likelihoodScale N * ((N:ℝ) * scTau N ^ 2 * Y ^ 2 * z) :=
    mul_nonneg hp0.le (mul_nonneg (mul_nonneg (mul_nonneg hx0.le (by positivity)) (by positivity)) hz0.le)
  have hX0 : 0 ≤ (N:ℝ) * scTau N ^ 4 * z * h + likelihoodScale N * (charge N / z) +
      likelihoodScale N * ((N : ℝ) * scTau N ^ 2 * Y ^ 2 * z) :=
    add_nonneg (add_nonneg hA0 hB0) hC0
  -- the exponent of `A = N τ⁴ z h`
  have hτ4 : scTau N ^ 4 = (N:ℝ) ^ ((-400776:ℝ) * eta) := by
    rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have hA : (N:ℝ) * scTau N ^ 4 * z * h ≤
      (N:ℝ) ^ ((1:ℝ) + (-400776:ℝ) * eta + (-565751:ℝ) * eta) * h := by
    have e : (N:ℝ) ^ ((1:ℝ) + (-400776:ℝ) * eta + (-565751:ℝ) * eta) =
        (N:ℝ) * (N:ℝ) ^ ((-400776:ℝ) * eta) * (N:ℝ) ^ ((-565751:ℝ) * eta) := by
      rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
    rw [e, hτ4]
    apply mul_le_mul_of_nonneg_right _ hh0.le
    exact mul_le_mul_of_nonneg_left hzr' (by positivity)
  -- the exponent of `q / z`
  have hqz : charge N / z ≤ (N:ℝ) ^ (-(261 / 1000 : ℝ)) := by
    rw [hq, div_le_iff₀ hz0]
    calc (N:ℝ) ^ (-1:ℝ) = (N:ℝ) ^ (-(261 / 1000 : ℝ)) * (N:ℝ) ^ (-(739 / 1000 : ℝ)) := by
          rw [← Real.rpow_add hx0]; norm_num
      _ ≤ (N:ℝ) ^ (-(261 / 1000 : ℝ)) * z := mul_le_mul_of_nonneg_left hz (by positivity)
  -- the first term, times `K`
  have hKA : 2 * K ^ 3 * ((N:ℝ) * scTau N ^ 4 * z * h) ≤
      (N:ℝ) ^ (-(2 / 100000 : ℝ)) * (likelihoodScale N * h) := by
    calc 2 * K ^ 3 * ((N:ℝ) * scTau N ^ 4 * z * h) ≤ (N:ℝ) ^ (1 / 100000 : ℝ) * ((N:ℝ) * scTau N ^ 4 * z * h) :=
          mul_le_mul_of_nonneg_right h2K hA0
      _ ≤ (N:ℝ) ^ (1 / 100000 : ℝ) * ((N:ℝ) ^ ((1:ℝ) + (-400776:ℝ) * eta + (-565751:ℝ) * eta) * h) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = (N:ℝ) ^ ((1 / 100000 : ℝ) + ((1:ℝ) + (-400776:ℝ) * eta + (-565751:ℝ) * eta)) * h := by
          rw [Real.rpow_add hx0 (1 / 100000 : ℝ)]; ring
      _ ≤ (N:ℝ) ^ ((-(2 / 100000 : ℝ)) + (100315:ℝ) * eta) * h := by
          apply mul_le_mul_of_nonneg_right _ hh0.le
          apply Real.rpow_le_rpow_of_exponent_le hx1
          simp only [eta]; norm_num
      _ = (N:ℝ) ^ (-(2 / 100000 : ℝ)) * (likelihoodScale N * h) := by
          rw [hp, Real.rpow_add hx0]; ring
  -- the second term, times `K`
  have hKB : K * (likelihoodScale N * (charge N / z)) ≤
      (N:ℝ) ^ (-(2 / 100000 : ℝ)) * (likelihoodScale N * h) := by
    calc K * (likelihoodScale N * (charge N / z))
        ≤ (N:ℝ) ^ (1 / 100000 : ℝ) * (likelihoodScale N * (N:ℝ) ^ (-(261 / 1000 : ℝ))) :=
          mul_le_mul hK_le (mul_le_mul_of_nonneg_left hqz hp0.le) (mul_nonneg hp0.le (div_nonneg (by rw [hq]; positivity) hz0.le)) (by positivity)
      _ = likelihoodScale N * (N:ℝ) ^ ((1 / 100000 : ℝ) + (-(261 / 1000 : ℝ))) := by
          rw [Real.rpow_add hx0]; ring
      _ ≤ likelihoodScale N * (N:ℝ) ^ ((-(2 / 100000 : ℝ)) + (-260880:ℝ) * eta) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by simp only [eta]; norm_num)) hp0.le
      _ = (N:ℝ) ^ (-(2 / 100000 : ℝ)) * (likelihoodScale N * (N:ℝ) ^ ((-260880:ℝ) * eta)) := by
          rw [Real.rpow_add hx0]; ring
      _ ≤ (N:ℝ) ^ (-(2 / 100000 : ℝ)) * (likelihoodScale N * h) := by
          rw [← hH]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHh hp0.le) (by positivity)
  have hfin : K * ((N:ℝ) * scTau N ^ 4 * z * h + likelihoodScale N * (charge N / z) +
      likelihoodScale N * ((N : ℝ) * scTau N ^ 2 * Y ^ 2 * z)) ≤
      2 * ((N:ℝ) ^ (-(2 / 100000 : ℝ)) * (likelihoodScale N * h)) := by
    have f1 : K * (likelihoodScale N * ((N:ℝ) * scTau N ^ 2 * Y ^ 2 * z)) ≤
        K * (K ^ 2 * ((N:ℝ) * scTau N ^ 4 * z * h)) := mul_le_mul_of_nonneg_left hC2 hK0
    have f2 : K * ((N:ℝ) * scTau N ^ 4 * z * h) ≤ K ^ 3 * ((N:ℝ) * scTau N ^ 4 * z * h) :=
      mul_le_mul_of_nonneg_right hKK hA0
    have f3 : K * (K ^ 2 * ((N:ℝ) * scTau N ^ 4 * z * h)) = K ^ 3 * ((N:ℝ) * scTau N ^ 4 * z * h) := by ring
    have e0 : K * ((N:ℝ) * scTau N ^ 4 * z * h + likelihoodScale N * (charge N / z) +
        likelihoodScale N * ((N : ℝ) * scTau N ^ 2 * Y ^ 2 * z)) =
        K * ((N:ℝ) * scTau N ^ 4 * z * h) + K * (likelihoodScale N * (charge N / z)) +
        K * (likelihoodScale N * ((N : ℝ) * scTau N ^ 2 * Y ^ 2 * z)) := by ring
    have e1 : 2 * ((N:ℝ) ^ (-(2 / 100000 : ℝ)) * (likelihoodScale N * h)) =
        (N:ℝ) ^ (-(2 / 100000 : ℝ)) * (likelihoodScale N * h) + (N:ℝ) ^ (-(2 / 100000 : ℝ)) * (likelihoodScale N * h) := by ring
    have e2 : 2 * K ^ 3 * ((N:ℝ) * scTau N ^ 4 * z * h) = K ^ 3 * ((N:ℝ) * scTau N ^ 4 * z * h) + K ^ 3 * ((N:ℝ) * scTau N ^ 4 * z * h) := by ring
    rw [e0, e1]
    linarith [hKA, hKB, f1, f2, f3, e2]
  have hfinal : (N:ℝ) ^ (-(2 / 100000 : ℝ)) * 2 ≤ (N:ℝ) ^ (-(1 / 100000 : ℝ)) := by
    have e : (N:ℝ) ^ (-(1 / 100000 : ℝ)) = (N:ℝ) ^ (-(2 / 100000 : ℝ)) * (N:ℝ) ^ (1 / 100000 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  calc C * logScale N ^ m * ((N : ℝ) * scTau N ^ 4 * z * h + likelihoodScale N * (charge N / z) +
        likelihoodScale N * ((N : ℝ) * scTau N ^ 2 * Y ^ 2 * z))
      ≤ K * ((N:ℝ) * scTau N ^ 4 * z * h + likelihoodScale N * (charge N / z) +
        likelihoodScale N * ((N : ℝ) * scTau N ^ 2 * Y ^ 2 * z)) :=
        mul_le_mul_of_nonneg_right hCL hX0
    _ ≤ 2 * ((N:ℝ) ^ (-(2 / 100000 : ℝ)) * (likelihoodScale N * h)) := hfin
    _ = ((N:ℝ) ^ (-(2 / 100000 : ℝ)) * 2) * (likelihoodScale N * h) := by ring
    _ ≤ (N:ℝ) ^ (-(1 / 100000 : ℝ)) * (likelihoodScale N * h) :=
        mul_le_mul_of_nonneg_right hfinal (by positivity)

/-- **V1', smallness** (`sts_small`): the threshold `Λ = Ct L^mt` makes `8 Λ L sqrt(h/p) ≤ τ` for large `N`,
for `0 ≤ h ≤ sch1 N` (corrected hypothesis, see the module comment). -/
theorem sts_small (Ct : ℝ) (mt : ℕ) : ∃ N₀ : ℕ, ∀ (N : ℕ) (h : ℝ), N₀ ≤ N → 0 ≤ h → h ≤ sch1 N →
    8 * (Ct * logScale N ^ mt) * logScale N * Real.sqrt (h / likelihoodScale N) ≤ scTau N := by
  have hA := sts_ev (8 * |Ct|) (1 / 100) (by norm_num)
  have hB := sts_logpow (mt + 1) (δ := 1 / 100) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hA.and (hB.and (Filter.eventually_ge_atTop 2)))
  refine ⟨N₀, fun N h hN h0 hh => ?_⟩
  obtain ⟨hA', hB', hN2⟩ := hN₀ N hN
  have hx2 : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hx0 : (0:ℝ) < N := by linarith
  have hx1 : (1:ℝ) ≤ N := by linarith
  have hL1 := stg_log_ge_one N hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hp : likelihoodScale N = (N:ℝ) ^ ((100315:ℝ) * eta) := stg_p_eq N
  have hsch : sch1 N = (N:ℝ) ^ ((-219583:ℝ) * eta) := by rw [sch1, stg_powScale_eq]; norm_num
  have hτ : scTau N = (N:ℝ) ^ ((-100194:ℝ) * eta) := stg_scTau_eq N
  have hp0 : 0 < likelihoodScale N := by rw [hp]; positivity
  have hS0 : 0 ≤ Real.sqrt (h / likelihoodScale N) := Real.sqrt_nonneg _
  have hS : Real.sqrt (h / likelihoodScale N) ≤ (N:ℝ) ^ (-(1599 / 10000 : ℝ)) := by
    have hle : h / likelihoodScale N ≤ ((N:ℝ) ^ (-(1599 / 10000 : ℝ))) ^ 2 := by
      calc h / likelihoodScale N ≤ sch1 N / likelihoodScale N := by gcongr
        _ = (N:ℝ) ^ ((-219583:ℝ) * eta - (100315:ℝ) * eta) := by
          rw [hsch, hp, Real.rpow_sub hx0]
        _ ≤ (N:ℝ) ^ (2 * (-(1599 / 10000 : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by simp only [eta]; norm_num)
        _ = ((N:ℝ) ^ (-(1599 / 10000 : ℝ))) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
    calc Real.sqrt (h / likelihoodScale N) ≤ Real.sqrt (((N:ℝ) ^ (-(1599 / 10000 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = (N:ℝ) ^ (-(1599 / 10000 : ℝ)) := Real.sqrt_sq (by positivity)
  have hCt : Ct * logScale N ^ mt ≤ |Ct| * logScale N ^ mt :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hL0 _)
  have h1 : 8 * (Ct * logScale N ^ mt) * logScale N ≤ 8 * |Ct| * logScale N ^ (mt + 1) := by
    have : 8 * (Ct * logScale N ^ mt) * logScale N ≤ 8 * (|Ct| * logScale N ^ mt) * logScale N :=
      mul_le_mul_of_nonneg_right (by linarith) hL0
    calc 8 * (Ct * logScale N ^ mt) * logScale N ≤ 8 * (|Ct| * logScale N ^ mt) * logScale N := this
      _ = 8 * |Ct| * logScale N ^ (mt + 1) := by ring
  have h2 : 8 * |Ct| * logScale N ^ (mt + 1) ≤ (N:ℝ) ^ (2 / 100 : ℝ) := by
    calc 8 * |Ct| * logScale N ^ (mt + 1) ≤ (N:ℝ) ^ (1 / 100 : ℝ) * (N:ℝ) ^ (1 / 100 : ℝ) :=
          mul_le_mul hA' hB' (pow_nonneg hL0 _) (by positivity)
      _ = (N:ℝ) ^ (2 / 100 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  calc 8 * (Ct * logScale N ^ mt) * logScale N * Real.sqrt (h / likelihoodScale N)
      ≤ 8 * |Ct| * logScale N ^ (mt + 1) * Real.sqrt (h / likelihoodScale N) :=
        mul_le_mul_of_nonneg_right h1 hS0
    _ ≤ (N:ℝ) ^ (2 / 100 : ℝ) * Real.sqrt (h / likelihoodScale N) :=
        mul_le_mul_of_nonneg_right h2 hS0
    _ ≤ (N:ℝ) ^ (2 / 100 : ℝ) * (N:ℝ) ^ (-(1599 / 10000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (N:ℝ) ^ ((2 / 100 : ℝ) + (-(1599 / 10000 : ℝ))) := by rw [Real.rpow_add hx0]
    _ ≤ (N:ℝ) ^ ((-100194:ℝ) * eta) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by simp only [eta]; norm_num)
    _ = scTau N := hτ.symm

end ChaosF.Proofs
