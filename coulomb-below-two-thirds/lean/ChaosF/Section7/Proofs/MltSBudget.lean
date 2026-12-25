module

public import ChaosF.Section7.RestartDefs

/-! # Exponent budget for the multiplier sums (Job MS)

Exponents of `N` in units of `eta = 10^-6` (source: `Setting/Scales.lean`, `Section6/PredDefs.lean`, `RestartDefs.lean`, `RepulsiveChaos/Setting/Basic.lean`):
* `charge N = N^(-1)`, `scTau = N^(-100194 eta)`, `scRf = N^(-501919 eta)`, `scRho = N^(-565751 eta)`,
* `likelihoodScale = N^(100315 eta)`, `sch1 = N^(-219583 eta)`, `scH = N^(-260880 eta)`,
* `gz 2 N = N^(0.04 eta)`, `gg = charge tau / R^2 = N^(-1 - 96356 eta)`... i.e. `gg = N^(-1) N^(-100194 eta) N^(1003838 eta)`,
* `GG = gz 2 * gg`, exponent `-1 + (-96356 + 0.04) eta`, `ff = N tau R^2`, exponent `1 - 104032 eta`.

Count target (`MultSums.count`), `N * L.ℓ * rho * ff * GG^4`:
* outer level (`L.ℓ = scTau`): exponent `1 - 155400.84 eta`, i.e. `N^(-0.1554)`,
* inner level (`L.ℓ = sch1`): exponent `1 - 274789.84 eta`, i.e. `N^(-0.2748)`.

Budget `tiny L c = N^(-c) (p h)` with `c = 1/100` (`10000 eta`):
* outer level (`L.I.h = sch1`): `p h = N^(-119268 eta)`,
* inner level (`L.I.h = scH`): `p h = N^(-160565 eta)`.

The count target beats the budget with the power `N^(1/50)` of room for the logarithmic constant `Λ₁ = C L^m`:
outer `-155400.84 + 20000 = -135400.84 < -119268 - 10000 = -129268`, inner `-274789.84 + 20000 < -170565`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set Classical

theorem mlt_rpow_nat (x a : ℝ) (hx : 0 ≤ x) (n : ℕ) : (x ^ a) ^ n = x ^ ((n : ℝ) * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm]

theorem mlt_powScale_eq (j : ℤ) (N : ℕ) : powScale j N = (N : ℝ) ^ ((j : ℝ) * eta) := rfl

theorem mlt_charge_eq (N : ℕ) : charge N = (N : ℝ) ^ (-1 : ℝ) := by
  rw [Real.rpow_neg_one]
  rfl

theorem mlt_scRho_eq (N : ℕ) : scRho N = (N : ℝ) ^ ((-565751 : ℝ) * eta) := by
  rw [scRho, mlt_powScale_eq]
  norm_num

theorem mlt_scTau_eq (N : ℕ) : scTau N = (N : ℝ) ^ ((-100194 : ℝ) * eta) := by
  rw [scTau, mlt_powScale_eq]
  norm_num

theorem mlt_scRf_eq (N : ℕ) : scRf N = (N : ℝ) ^ ((-501919 : ℝ) * eta) := by
  rw [scRf, mlt_powScale_eq]
  norm_num

theorem mlt_sch1_eq (N : ℕ) : sch1 N = (N : ℝ) ^ ((-219583 : ℝ) * eta) := by
  rw [sch1, mlt_powScale_eq]
  norm_num

theorem mlt_scH_eq (N : ℕ) : scH N = (N : ℝ) ^ ((-260880 : ℝ) * eta) := by
  rw [scH, mlt_powScale_eq]
  norm_num

theorem mlt_p_eq (N : ℕ) : likelihoodScale N = (N : ℝ) ^ ((100315 : ℝ) * eta) := by
  rw [likelihoodScale_eq, mlt_powScale_eq]
  norm_num

theorem mlt_ff_eq (N : ℕ) (hN : 0 < (N : ℝ)) :
    ff N = (N : ℝ) ^ ((1 : ℝ) + (-100194 : ℝ) * eta + 2 * ((-501919 : ℝ) * eta)) := by
  unfold ff
  rw [mlt_scTau_eq, mlt_scRf_eq, mlt_rpow_nat _ _ hN.le 2]
  rw [Real.rpow_add hN, Real.rpow_add hN, Real.rpow_one]
  norm_num

theorem mlt_gg_eq (N : ℕ) (hN : 0 < (N : ℝ)) :
    gg N = (N : ℝ) ^ ((-1 : ℝ) + (-100194 : ℝ) * eta + (-2) * ((-501919 : ℝ) * eta)) := by
  unfold gg
  rw [mlt_charge_eq, mlt_scTau_eq, mlt_scRf_eq, mlt_rpow_nat _ _ hN.le 2]
  rw [div_eq_mul_inv, ← Real.rpow_neg hN.le, ← Real.rpow_add hN, ← Real.rpow_add hN]
  norm_num

theorem mlt_GG_eq (N : ℕ) (hN : 0 < (N : ℝ)) :
    GG N = (N : ℝ) ^ ((2 * (eta / 50)) + ((-1 : ℝ) + (-100194 : ℝ) * eta + (-2) * ((-501919 : ℝ) * eta))) := by
  rw [GG, gz, mlt_gg_eq N hN, ← Real.rpow_add hN]

/-- The count target as one power: `N * ℓ * ρ * (f * G^4) = N^(1 + ℓe + ...)` when `ℓ = N^ℓe`. -/
theorem mlt_count_exp (N : ℕ) (hN : 0 < N) (ℓ ℓe : ℝ) (hℓ : ℓ = (N : ℝ) ^ ℓe) :
    (N : ℝ) * ℓ * scRho N * (ff N * GG N ^ 4) =
      (N : ℝ) ^ ((1 : ℝ) + ℓe + (-565751 : ℝ) * eta + ((1 : ℝ) + (-100194 : ℝ) * eta + 2 * ((-501919 : ℝ) * eta)) +
        4 * ((2 * (eta / 50)) + ((-1 : ℝ) + (-100194 : ℝ) * eta + (-2) * ((-501919 : ℝ) * eta)))) := by
  have hX0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hℓ, mlt_scRho_eq, mlt_ff_eq N hX0, mlt_GG_eq N hX0, mlt_rpow_nat _ _ hX0.le 4]
  rw [show (N : ℝ) * (N : ℝ) ^ ℓe = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ℓe by rw [Real.rpow_one]]
  simp only [← Real.rpow_add hX0]
  congr 1
  push_cast
  ring

/-- **The count bound beats the budget** (outer and inner level): `Λ₁ N ℓ ρ f G^4 ≤ N^{-1/100} p h`
when `Λ₁ ≤ N^{1/50}` (the logarithmic constant is absorbed). -/
theorem mlt_count_budget (N : ℕ) (hN : 2 ≤ N) (L : Restart N) (hL : L.Outer ∨ L.InnerL) (Λ₁ : ℝ)
    (_hΛ₀ : 0 ≤ Λ₁) (hΛ : Λ₁ ≤ (N : ℝ) ^ ((1 : ℝ) / 50)) :
    Λ₁ * (N * L.ℓ * scRho N * (ff N * GG N ^ 4)) ≤ tiny L (1 / 100) := by
  have hN0 : 0 < N := by omega
  have hX0 : (0 : ℝ) < N := by exact_mod_cast hN0
  have hX1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rcases hL with ⟨hh, -, hℓ, -⟩ | ⟨hh, -, hℓ, -⟩
  · have hℓ' : L.ℓ = (N : ℝ) ^ ((-100194 : ℝ) * eta) := by rw [hℓ, mlt_scTau_eq]
    have hh' : L.I.h = (N : ℝ) ^ ((-219583 : ℝ) * eta) := by rw [hh, mlt_sch1_eq]
    have hT : tiny L (1 / 100) = (N : ℝ) ^ ((-(1 / 100) : ℝ) + (100315 : ℝ) * eta + (-219583 : ℝ) * eta) := by
      unfold tiny
      rw [hh', mlt_p_eq, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
      congr 1
      ring
    rw [mlt_count_exp N hN0 _ _ hℓ', hT]
    calc Λ₁ * (N : ℝ) ^ _ ≤ (N : ℝ) ^ ((1 : ℝ) / 50) * (N : ℝ) ^ _ :=
          mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = (N : ℝ) ^ ((1 : ℝ) / 50 + _) := (Real.rpow_add hX0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by simp only [eta]; norm_num)
  · have hℓ' : L.ℓ = (N : ℝ) ^ ((-219583 : ℝ) * eta) := by rw [hℓ, mlt_sch1_eq]
    have hh' : L.I.h = (N : ℝ) ^ ((-260880 : ℝ) * eta) := by rw [hh, mlt_scH_eq]
    have hT : tiny L (1 / 100) = (N : ℝ) ^ ((-(1 / 100) : ℝ) + (100315 : ℝ) * eta + (-260880 : ℝ) * eta) := by
      unfold tiny
      rw [hh', mlt_p_eq, ← Real.rpow_add hX0, ← Real.rpow_add hX0]
      congr 1
      ring
    rw [mlt_count_exp N hN0 _ _ hℓ', hT]
    calc Λ₁ * (N : ℝ) ^ _ ≤ (N : ℝ) ^ ((1 : ℝ) / 50) * (N : ℝ) ^ _ :=
          mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = (N : ℝ) ^ ((1 : ℝ) / 50 + _) := (Real.rpow_add hX0 _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by simp only [eta]; norm_num)


/-- The Euler-type nonnegativity of the scale `ε`. -/
theorem mlt_eps_nonneg (F : Pred) (N : ℕ) : 0 ≤ F.E.ε N := by
  unfold Env.ε
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- **Strong from count** (L8390-8412): the strong sum is at most the count sum, because a changing factor `(i,k)` is present for each `j` of the filter. -/
theorem mlt_strong_of_count {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ Λ Λ₁ c : ℝ) (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    (hQ : ∀ i j, Q i j → ∃ k ∈ S, k ≠ i ∧ k ≠ j ∧ Chg F L back Z Λ i k)
    (hcount : ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j *
      (((S.erase i).erase j).filter (Chg F L back Z Λ i)).card ≤ Λ₁ * (N * L.ℓ * scRho N * (ff N * GG N ^ 4)))
    (hbud : Λ₁ * (N * L.ℓ * scRho N * (ff N * GG N ^ 4)) ≤ tiny L c) :
    ∀ z ∈ Icc (F.E.ε N) (scRho N), ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => Q i j),
      Uw F L back Z y κ z (Icc L.I.b L.T') i j ≤ tiny L c := by
  intro z hz
  refine le_trans ?_ ((hcount z hz).trans hbud)
  apply Finset.sum_le_sum
  intro i _
  have hz0 : 0 ≤ z := le_trans (mlt_eps_nonneg F N) hz.1
  have hUw : ∀ j, 0 ≤ Uw F L back Z y κ z (Icc L.I.b L.T') i j := by
    intro j
    unfold Uw
    split_ifs
    · exact div_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hz0
    · exact le_rfl
  calc ∑ j ∈ (S.erase i).filter (fun j => Q i j), Uw F L back Z y κ z (Icc L.I.b L.T') i j
      ≤ ∑ j ∈ (S.erase i).filter (fun j => Q i j), Uw F L back Z y κ z (Icc L.I.b L.T') i j *
          (((S.erase i).erase j).filter (Chg F L back Z Λ i)).card := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_filter, Finset.mem_erase] at hj
        obtain ⟨k, hkS, hki, hkj, hk⟩ := hQ i j hj.2
        have hmem : k ∈ ((S.erase i).erase j).filter (Chg F L back Z Λ i) := by
          rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase]
          exact ⟨⟨hkj, hki, hkS⟩, hk⟩
        have hcard : (1 : ℝ) ≤ (((S.erase i).erase j).filter (Chg F L back Z Λ i)).card := by
          exact_mod_cast Finset.card_pos.2 ⟨k, hmem⟩
        exact le_mul_of_one_le_right (hUw j) hcard
    _ ≤ ∑ j ∈ S.erase i, Uw F L back Z y κ z (Icc L.I.b L.T') i j *
          (((S.erase i).erase j).filter (Chg F L back Z Λ i)).card := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro j _ _
        exact mul_nonneg (hUw j) (Nat.cast_nonneg _)

/-- The logarithmic constant is eventually below the power `N^{1/50}`. -/
theorem mlt_log_pow_le (C : ℝ) (hC : 0 < C) (m : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, C * logScale N ^ m ≤ (N : ℝ) ^ ((1 : ℝ) / 50) := by
  have hlo := isLittleO_log_rpow_rpow_atTop (m : ℝ) (show (0 : ℝ) < 1 / 50 by norm_num)
  have hb := hlo.def (show (0 : ℝ) < 1 / (C * 2 ^ m) by positivity)
  have hT : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [hT.eventually hb, Filter.eventually_ge_atTop 2] with N hbN hN2
  have hx2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hbN' : Real.log N ^ m ≤ 1 / (C * 2 ^ m) * (N : ℝ) ^ ((1 : ℝ) / 50) := by
    have h1 := hbN
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogN _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
    rwa [Real.rpow_natCast] at h1
  have hlog2 : Real.log (2 * N) ≤ 2 * Real.log N := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hx2
    linarith
  have hL2 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have h2 : logScale N ^ m ≤ (2 * Real.log N) ^ m := by
    show Real.log (2 * N) ^ m ≤ _
    gcongr
  have hCpos : 0 < C * 2 ^ m := by positivity
  calc C * logScale N ^ m ≤ C * (2 * Real.log N) ^ m := mul_le_mul_of_nonneg_left h2 hC.le
    _ = (C * 2 ^ m) * Real.log N ^ m := by rw [mul_pow]; ring
    _ ≤ (C * 2 ^ m) * (1 / (C * 2 ^ m) * (N : ℝ) ^ ((1 : ℝ) / 50)) :=
        mul_le_mul_of_nonneg_left hbN' hCpos.le
    _ = (N : ℝ) ^ ((1 : ℝ) / 50) := by
        rw [← mul_assoc, mul_one_div_cancel hCpos.ne', one_mul]

end ChaosF.Proofs
