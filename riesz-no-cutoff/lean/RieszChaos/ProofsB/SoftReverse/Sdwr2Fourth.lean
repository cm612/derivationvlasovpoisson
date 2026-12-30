module

public import RieszChaos.ProofsB.SoftReverse.SdwrStmt
public import RieszChaos.ProofsB.SoftReverse.SdscFinal
public import RieszChaos.ProofsB.SoftReverse.Sdsb3Family
public import RieszChaos.ProofsB.ECTelescoping

/-! # R2 `sdwr_fourth`: the fourth-moment modulus of the pair statistics (prefix `sdwr_`)

From `sdsc_fourth_final` (with `d = N^{-σ}`): the condition `1 ≤ N² d³` holds for all `N ≥ 1`
since `σ < 1/3`; `1 + ℓ ≤ 2ℓ` holds for `N ≥ ⌈exp(1/σ)⌉₊` where `ℓ = σ log N ≥ 1`. The sign
`-O.P` is removed by `pairKernelAverage_neg`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

lemma sdwr_one_le_N2_d3 (σ : ℝ) (hσ : σ < 1 / 3) (N : ℕ) (hN : 1 ≤ N) :
    1 ≤ (N : ℝ) ^ 2 * softCutoffScale σ N ^ 3 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have e : softCutoffScale σ N ^ 3 = (N : ℝ) ^ (-(3 * σ)) := by
    unfold softCutoffScale
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 1
    push_cast
    ring
  have h2 : (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_two _).symm
  rw [e, h2, ← Real.rpow_add hNpos]
  apply Real.one_le_rpow hn1
  linarith

/-- **R2 `sdwr_fourth`.** The fourth-moment modulus of the pair statistics of `-O.P 0 ·`. -/
theorem sdwr_fourth : SdwrFourthStmt := by
  intro σ hσ0 hσ χ C C₁ hC₁
  obtain ⟨C', hC'0, hC'⟩ := sdsc_fourth_final C C₁ hC₁
  refine ⟨4 * C', by linarith, ⌈Real.exp (1 / σ)⌉₊, ?_⟩
  intro T fd Φ O hD N hN s hs t ht
  have hexpσ : (0 : ℝ) < Real.exp (1 / σ) := Real.exp_pos _
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (lt_of_lt_of_le (Nat.ceil_pos.2 hexpσ) hN)
  have hexp : Real.exp (1 / σ) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have h3σ : 3 < 1 / σ := by
    rw [lt_div_iff₀ hσ0]
    linarith
  have hadd : 1 / σ + 1 ≤ Real.exp (1 / σ) := Real.add_one_le_exp _
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hℓ : 1 ≤ softLogScale σ N := by
    rw [sdsb_softLog σ N hN1]
    have hlog : 1 / σ ≤ Real.log N := by
      have := Real.log_le_log hexpσ hexp
      rwa [Real.log_exp] at this
    have hm := mul_le_mul_of_nonneg_left hlog hσ0.le
    rw [mul_one_div_cancel hσ0.ne'] at hm
    linarith
  have hD' := hD N hN2
  have hpow := sdwr_one_le_N2_d3 σ hσ N hN1
  have hfin := hC' (softCutoffScale σ N) T χ (fd N) (Φ N) hD' (O N) N hpow s hs t ht
  have hint : ∀ Z : Config N,
      (pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
        - pairKernelAverage (fun z w => -(O N).P 0 s z w) Z) ^ 4
        = (pairKernelAverage ((O N).P 0 t) Z - pairKernelAverage ((O N).P 0 s) Z) ^ 4 := by
    intro Z
    rw [pairKernelAverage_neg, pairKernelAverage_neg]
    ring
  have hL : Real.log (1 / softCutoffScale σ N) = softLogScale σ N := rfl
  rw [hL] at hfin
  have hsa : 0 ≤ |t - s| := abs_nonneg _
  have h1 : (1 + softLogScale σ N) * |t - s| ≤ 2 * (softLogScale σ N * |t - s|) := by
    nlinarith
  have h2 : ((1 + softLogScale σ N) * |t - s|) ^ 2 ≤ (2 * (softLogScale σ N * |t - s|)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  calc ∫ Z : Config N,
        (pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
          - pairKernelAverage (fun z w => -(O N).P 0 s z w) Z) ^ 4
          ∂(initialProductLaw (fd N 0) N)
      = ∫ Z : Config N, (pairKernelAverage ((O N).P 0 t) Z - pairKernelAverage ((O N).P 0 s) Z) ^ 4
          ∂(initialProductLaw (fd N 0) N) := by simp only [hint]
    _ ≤ C' * ((1 + softLogScale σ N) * |t - s|) ^ 2 := hfin
    _ ≤ C' * (2 * (softLogScale σ N * |t - s|)) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 hC'0
    _ = 4 * C' * (softLogScale σ N * |t - s|) ^ 2 := by ring

end RieszChaos.ProofsB
