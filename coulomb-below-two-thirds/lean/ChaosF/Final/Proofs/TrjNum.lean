module

public import ChaosF.Final.Proofs.TrjDefs

/-! # Part F, `trj_small`: numerics (brief item (3), part (d)); prefix `trj_`

`trj_pplus_ratio`: `p₊ / h ≤ 3 N^{2/5}` (copied from `trj_numerics` in TrjSmallB). `trj_numerics'`: the variant with a polylogarithmic factor. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

theorem trj_pplus_ratio : ∀ N : ℕ, 2 ≤ N →
      0 ≤ ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N ∧
    ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N ≤ 3 * (N : ℝ) ^ (2 / 5 : ℝ) := by
  intro N hN
  have hx1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hH : ChaosF.scH N = (N : ℝ) ^ (-260880 * ChaosF.eta) := by
    unfold ChaosF.scH ChaosF.powScale; congr 1; push_cast; ring
  have hA : ChaosF.likelihoodScale N = (N : ℝ) ^ (100315 * ChaosF.eta) := rfl
  have hD : ChaosF.scD N = (N : ℝ) ^ (-(1 / 3) : ℝ) := rfl
  have hW : ChaosF.scW N = (N : ℝ) ^ (-80276 * ChaosF.eta) := by
    unfold ChaosF.scW ChaosF.powScale; congr 1; push_cast; ring
  have hHpos : 0 < ChaosF.scH N := by rw [hH]; exact Real.rpow_pos_of_pos hx0 _
  have hApos : 0 < ChaosF.likelihoodScale N := by rw [hA]; exact Real.rpow_pos_of_pos hx0 _
  have hX : ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ) =
      (N : ℝ) ^ (-(1 / 3) + (2 / 3) * 80276 * ChaosF.eta) := by
    rw [hD, hW, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1; ring
  have hXpos : 0 < ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ) := by
    rw [hX]; exact Real.rpow_pos_of_pos hx0 _
  have hP : ChaosF.pPlus (ChaosF.scH N) N =
      ChaosF.likelihoodScale N * (1 + ChaosF.scH N / min (ChaosF.scH N)
        (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ))) := rfl
  have hHX : ChaosF.scH N / (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ)) ≤ (N : ℝ) ^ (1 / 50 : ℝ) := by
    rw [hH, hX, ← Real.rpow_sub hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    unfold ChaosF.eta; norm_num
  have hq0 : 0 ≤ ChaosF.scH N / min (ChaosF.scH N) (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ)) := by
    apply div_nonneg hHpos.le
    exact le_min hHpos.le hXpos.le
  have hq1 : ChaosF.scH N / min (ChaosF.scH N) (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ)) ≤
      1 + ChaosF.scH N / (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ)) := by
    have hnn : 0 ≤ ChaosF.scH N / (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ)) :=
      (div_pos hHpos hXpos).le
    rcases le_total (ChaosF.scH N) (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ)) with h | h
    · rw [min_eq_left h, div_self hHpos.ne']; linarith
    · rw [min_eq_right h]; linarith
  have hAH : ChaosF.likelihoodScale N / ChaosF.scH N = (N : ℝ) ^ (361195 * ChaosF.eta) := by
    rw [hA, hH, ← Real.rpow_sub hx0]; congr 1; ring
  have hone : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 50 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hdiv : ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N =
      (ChaosF.likelihoodScale N / ChaosF.scH N) *
        (1 + ChaosF.scH N / min (ChaosF.scH N) (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ))) := by
    rw [hP, mul_div_right_comm]
  have hnonneg : 0 ≤ ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N := by
    rw [hdiv, hAH]
    exact mul_nonneg (Real.rpow_nonneg hx0.le _) (by linarith)
  refine ⟨hnonneg, ?_⟩
  rw [hdiv, hAH]
  have hc2 : (N : ℝ) ^ (361195 * ChaosF.eta) * (1 + ChaosF.scH N / min (ChaosF.scH N)
      (ChaosF.scD N * ChaosF.scW N ^ (-(2 / 3) : ℝ))) ≤
      (N : ℝ) ^ (361195 * ChaosF.eta) * (3 * (N : ℝ) ^ (1 / 50 : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx0.le _)
  have hc3 : (N : ℝ) ^ (361195 * ChaosF.eta) * (3 * (N : ℝ) ^ (1 / 50 : ℝ)) ≤
      3 * (N : ℝ) ^ (2 / 5 : ℝ) := by
    have hsum : (N : ℝ) ^ (361195 * ChaosF.eta) * (N : ℝ) ^ (1 / 50 : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_add hx0]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      unfold ChaosF.eta; norm_num
    nlinarith [hsum]
  linarith

theorem trj_log_pow (M : ℕ) : ∀ᶠ N : ℕ in Filter.atTop,
    (Real.log (2 * (N : ℝ))) ^ M ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 100) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ) / 100) (M : ℝ) (by norm_num)).bound
    (by norm_num : (0 : ℝ) < 1)
  have hT : Filter.Tendsto (fun N : ℕ => 2 * (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [hT.eventually h1, Filter.eventually_ge_atTop 1] with N hN hN1
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) ≤ N := by linarith
  have hl0 : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
  have hpow : (2 * (N : ℝ)) ^ ((1 : ℝ) / 100) = 2 ^ ((1 : ℝ) / 100) * (N : ℝ) ^ ((1 : ℝ) / 100) :=
    Real.mul_rpow (by norm_num) hx0
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 100) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 100) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hNnn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 100) := Real.rpow_nonneg hx0 _
  simp only [Real.norm_eq_abs] at hN
  rw [abs_of_nonneg (Real.rpow_nonneg hl0 _), abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.rpow_natCast, hpow] at hN
  have hm := mul_le_mul_of_nonneg_right h2 hNnn
  linarith

theorem trj_numerics' (K : ℝ) (hK : 0 ≤ K) (M : ℕ) :
    ∃ N₀ : ℕ, ∀ β : ℝ, 7 / 10 ≤ β ∧ β ≤ 739 / 1000 → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      K * ChaosF.logScale N ^ M * (ChaosF.likelihoodScale N * (ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N)) ≤
        (N : ℝ) ^ 2 * ChaosF.coreRadius β N ^ 2 := by
  have hLM := trj_log_pow M
  have hK6 : ∀ᶠ N : ℕ in Filter.atTop, 6 * K ≤ (N : ℝ) ^ (11685 / 1000000 : ℝ) := by
    have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 11685 / 1000000)).comp
      tendsto_natCast_atTop_atTop
    exact ht.eventually_ge_atTop (6 * K)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hLM
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hK6
  refine ⟨max N₁ N₂, fun β hβ N hN hN2 => ?_⟩
  set g : ℝ := (2 - 2 * β) - ((1 : ℝ) / 100 + 100315 * ChaosF.eta + 2 / 5) with hgdef
  have hg : (11685 / 1000000 : ℝ) ≤ g := by
    rw [hgdef]; unfold ChaosF.eta; linarith [hβ.2]
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hx0 : (0 : ℝ) < N := by linarith
  obtain ⟨hk0, hk1⟩ := trj_pplus_ratio N hN2
  have hL' : Real.log (2 * (N : ℝ)) ^ M ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 100) := hN₁ N (le_of_max_le_left hN)
  have h6 : 6 * K ≤ (N : ℝ) ^ g :=
    (hN₂ N (le_of_max_le_right hN)).trans (Real.rpow_le_rpow_of_exponent_le hx1 hg)
  have hLog : ChaosF.logScale N ^ M = Real.log (2 * (N : ℝ)) ^ M := rfl
  have hp : ChaosF.likelihoodScale N = (N : ℝ) ^ (100315 * ChaosF.eta) := rfl
  have hsplit : (N : ℝ) ^ (2 - 2 * β) =
      (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ (100315 * ChaosF.eta) * (N : ℝ) ^ ((2 : ℝ) / 5) * (N : ℝ) ^ g := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1
    rw [hgdef]
    ring
  have hcore : (N : ℝ) ^ 2 * ChaosF.coreRadius β N ^ 2 = (N : ℝ) ^ (2 - 2 * β) := by
    unfold ChaosF.coreRadius
    rw [← Real.rpow_two (N : ℝ), ← Real.rpow_two ((N : ℝ) ^ (-β)), ← Real.rpow_mul hx0.le,
      ← Real.rpow_add hx0]
    congr 1
    ring
  have hY : ChaosF.likelihoodScale N * (ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N) ≤
      (N : ℝ) ^ (100315 * ChaosF.eta) * (3 * (N : ℝ) ^ ((2 : ℝ) / 5)) := by
    rw [hp]
    exact mul_le_mul_of_nonneg_left hk1 (Real.rpow_nonneg hx0.le _)
  have hKL : K * ChaosF.logScale N ^ M ≤ K * (2 * (N : ℝ) ^ ((1 : ℝ) / 100)) := by
    rw [hLog]
    exact mul_le_mul_of_nonneg_left hL' hK
  have hpq : 0 ≤ ChaosF.likelihoodScale N * (ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N) :=
    mul_nonneg (by rw [hp]; exact Real.rpow_nonneg hx0.le _) hk0
  have hABC : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ (100315 * ChaosF.eta) * (N : ℝ) ^ ((2 : ℝ) / 5) :=
    by positivity
  calc K * ChaosF.logScale N ^ M * (ChaosF.likelihoodScale N * (ChaosF.pPlus (ChaosF.scH N) N / ChaosF.scH N))
      ≤ (K * (2 * (N : ℝ) ^ ((1 : ℝ) / 100))) * ((N : ℝ) ^ (100315 * ChaosF.eta) * (3 * (N : ℝ) ^ ((2 : ℝ) / 5))) :=
        mul_le_mul hKL hY hpq (mul_nonneg hK (by positivity))
    _ = (6 * K) * ((N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ (100315 * ChaosF.eta) * (N : ℝ) ^ ((2 : ℝ) / 5)) := by
        ring
    _ ≤ (N : ℝ) ^ g * ((N : ℝ) ^ ((1 : ℝ) / 100) * (N : ℝ) ^ (100315 * ChaosF.eta) * (N : ℝ) ^ ((2 : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_right h6 hABC
    _ = (N : ℝ) ^ (2 - 2 * β) := by rw [hsplit]; ring
    _ = (N : ℝ) ^ 2 * ChaosF.coreRadius β N ^ 2 := hcore.symm

end ChaosF.Proofs
