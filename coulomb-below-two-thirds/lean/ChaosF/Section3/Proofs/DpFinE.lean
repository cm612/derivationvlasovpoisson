module

public import ChaosF.Section3.Proofs.DpFinB
public import ChaosF.Section3.Proofs.DpCountA
public import ChaosF.Section3.Proofs.DpSetup

/-! # Part F, Section 3: one triple, with the constant `c0` of `dp_list` (prefix `dpfe_`)

`dpfe_triple` is `dpfb_triple` (DpFinB) with two changes: the constant `c0` of the list count
(`Cs` of `SampleTests`, which the frozen statement quantifies over) replaces `1`, and every fact that
depends on the recipients `R` (the triple `(lg, lf, lU)`, the bound `D2`, the numerics) is assumed only for
a nonempty `R`; for `R = ∅` the bound is trivial. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

theorem dpfe_triple {N : ℕ} (hN : 2 ≤ N)
    (N₀ : ℕ) (hN₀ : N₀ ≤ N)
    (hmr : ∀ N' : ℕ, N₀ ≤ N' → 2 ≤ N' → ∀ β' : ℝ, BetaRange β' → ∀ (lf lg lU : ℕ) (S2 : ℝ),
      S2 = sc (β' - 1) N' →
      (2 : ℝ) ^ lf * 2 ^ lg * min 1 ((2 : ℝ) ^ lU * sc eU N') ≤ sc (xiStar * eP) N' →
      (2 : ℝ) ^ lg ≤ 2 * ((2 : ℝ) ^ lf) ^ 2 * ((2 : ℝ) ^ lU * sc eU N') ^ 3 →
      2 ^ lf * sc ed0 N' ≤ sc (eD EStar) N' → 2 ^ lg * sc ed0 N' ≤ sc (eD EStar) N' →
      sc (19 / 10 * eP) N' ≤ 2 ^ lg * sc ed0 N' * min 1 (2 ^ lU * sc eU N') / S2 ∧
        2 ^ lg * sc ed0 N' * min 1 (2 ^ lU * sc eU N') / S2 ≤ sc (6 * eP) N')
    (β : ℝ) (hβ : BetaRange β) (c0 k Ca : ℝ) (m' : ℕ) (hc0 : 0 ≤ c0)
    (hk : likelihoodScale N ≤ k) (hCa : 0 ≤ Ca) (lf lg lU : ℕ)
    (R : Finset (Fin N)) (Pn : Fin N → Finset (Fin N)) (M a y D2 S2 : ℝ)
    (hM0 : 0 < M) (hS2 : S2 = sc (β - 1) N)
    (hlf : R.Nonempty → 2 ^ lf * sc ed0 N ≤ sc (eD EStar) N)
    (hlg : R.Nonempty → 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N)
    (hD2 : R.Nonempty → (2 : ℝ) ^ lg ≤ 2 * ((2 : ℝ) ^ lf) ^ 2 * ((2 : ℝ) ^ lU * sc eU N) ^ 3)
    (hcntA : R.Nonempty → sc (xiStar * eP) N ≤ 2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) →
      ((R.biUnion Pn).card : ℝ) ≤ dpfbXA Ca m' N k (2 ^ lf))
    (hcntB : R.Nonempty → 2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) ≤ sc (xiStar * eP) N →
      sc (19 / 10 * eP) N ≤ 2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / S2 →
      2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / S2 ≤ sc (6 * eP) N →
      ((R.biUnion Pn).card : ℝ) ≤ dpfbXB N k (2 ^ lg) (2 ^ lU * sc eU N) S2)
    (hL : R.Nonempty → ∀ n : ℝ, 1 ≤ n → ((R.biUnion Pn).card : ℝ) * (4 / M) * Real.log (2 * N) + 2 ≤ n →
      dpfaQ1 N a n → dpfaQ2 N (2 ^ lU * sc eU N) y D2 n →
      (R.card : ℝ) ≤ c0 * likelihoodScale N * sc (-(1 / 10000) * eP) N)
    (hnumA : R.Nonempty → sc (xiStar * eP) N ≤ 2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) →
      dpfaQ1 N a (dpfbXA Ca m' N k (2 ^ lf) * (4 / M) * Real.log (2 * N) + 2) ∧
        dpfaQ2 N (2 ^ lU * sc eU N) y D2 (dpfbXA Ca m' N k (2 ^ lf) * (4 / M) * Real.log (2 * N) + 2))
    (hnumB : R.Nonempty → 2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) ≤ sc (xiStar * eP) N →
      dpfaQ1 N a (dpfbXB N k (2 ^ lg) (2 ^ lU * sc eU N) S2 * (4 / M) * Real.log (2 * N) + 2) ∧
        dpfaQ2 N (2 ^ lU * sc eU N) y D2
          (dpfbXB N k (2 ^ lg) (2 ^ lU * sc eU N) S2 * (4 / M) * Real.log (2 * N) + 2)) :
    (R.card : ℝ) ≤ c0 * k * sc (-(1 / 20000) * eP) N := by
  have hL1 : (1 : ℝ) ≤ logScale N := dpc_logScale_ge hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog2 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hM4 : 0 ≤ (4 / M) * Real.log (2 * N) := mul_nonneg (div_nonneg (by norm_num) hM0.le) hlog2
  have hp : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
  have hk0 : 0 ≤ k := le_trans hp.le hk
  have hscN : 0 ≤ sc (-(1 / 10000) * eP) N := by
    unfold sc; exact Real.rpow_nonneg hNpos.le _
  have hscN2 : 0 ≤ sc (-(1 / 20000) * eP) N := by
    unfold sc; exact Real.rpow_nonneg hNpos.le _
  have hmax1 : ∀ x : ℝ, 0 ≤ max 1 x := fun x => le_max_of_le_left zero_le_one
  have hLpow : 0 ≤ logScale N ^ m' := pow_nonneg (by linarith) _
  have hfin : (R.card : ℝ) ≤ c0 * likelihoodScale N * sc (-(1 / 10000) * eP) N →
      (R.card : ℝ) ≤ c0 * k * sc (-(1 / 20000) * eP) N := by
    intro h
    have hmono : sc (-(1 / 10000) * eP) N ≤ sc (-(1 / 20000) * eP) N :=
      dps_sc_mono (by omega) (by linarith [dps_eP_pos])
    have hc1 : c0 * likelihoodScale N ≤ c0 * k := mul_le_mul_of_nonneg_left hk hc0
    have h1 : c0 * likelihoodScale N * sc (-(1 / 10000) * eP) N ≤ c0 * k * sc (-(1 / 20000) * eP) N :=
      mul_le_mul hc1 hmono hscN (mul_nonneg hc0 hk0)
    linarith
  rcases R.eq_empty_or_nonempty with hRe | hne
  · rw [hRe, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hc0 hk0) hscN2
  have hlf' := hlf hne
  have hlg' := hlg hne
  have hD2' := hD2 hne
  have hcntA' := hcntA hne
  have hcntB' := hcntB hne
  have hL' := hL hne
  have hnumA' := hnumA hne
  have hnumB' := hnumB hne
  apply hfin
  rcases le_total (sc (xiStar * eP) N) (2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N)) with hA | hB
  · -- case A
    have hc := hcntA' hA
    have hXA0 : 0 ≤ dpfbXA Ca m' N k (2 ^ lf) := by
      unfold dpfbXA
      exact mul_nonneg (mul_nonneg (mul_nonneg hCa hLpow) hk0) (hmax1 _)
    have hBu : ((R.biUnion Pn).card : ℝ) * (4 / M) * Real.log (2 * N) + 2 ≤
        dpfbXA Ca m' N k (2 ^ lf) * (4 / M) * Real.log (2 * N) + 2 := by
      have := mul_le_mul_of_nonneg_right hc hM4
      simp only [mul_assoc] at this ⊢
      linarith
    have hn1 : 1 ≤ dpfbXA Ca m' N k (2 ^ lf) * (4 / M) * Real.log (2 * N) + 2 := by
      have : 0 ≤ dpfbXA Ca m' N k (2 ^ lf) * (4 / M) * Real.log (2 * N) :=
        mul_nonneg (mul_nonneg hXA0 (div_nonneg (by norm_num) hM0.le)) hlog2
      linarith
    exact hL' _ hn1 hBu (hnumA' hA).1 (hnumA' hA).2
  · -- case B
    obtain ⟨h1, h2⟩ := hmr N hN₀ hN β hβ lf lg lU S2 hS2 hB hD2' hlf' hlg'
    have hc := hcntB' hB h1 h2
    have hS : 0 < S2 := by
      rw [hS2]; unfold sc; exact Real.rpow_pos_of_pos hNpos _
    have hsc0 : 0 ≤ sc ed0 N := by unfold sc; exact Real.rpow_nonneg hNpos.le _
    have hsc1 : 0 ≤ sc (-(1 / 2000) * eP) N := by unfold sc; exact Real.rpow_nonneg hNpos.le _
    have hW : 0 ≤ min 1 (2 ^ lU * sc eU N) := by
      have : 0 < sc eU N := dps_sc_pos hN eU
      exact le_min zero_le_one (by positivity)
    have hXB0 : 0 ≤ dpfbXB N k (2 ^ lg) (2 ^ lU * sc eU N) S2 := by
      unfold dpfbXB
      have hG : (0 : ℝ) ≤ 2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / S2 :=
        div_nonneg (mul_nonneg (mul_nonneg (by positivity) hsc0) hW) hS.le
      exact mul_nonneg (mul_nonneg (mul_nonneg hk0 hG) (hmax1 _)) hsc1
    have hBu : ((R.biUnion Pn).card : ℝ) * (4 / M) * Real.log (2 * N) + 2 ≤
        dpfbXB N k (2 ^ lg) (2 ^ lU * sc eU N) S2 * (4 / M) * Real.log (2 * N) + 2 := by
      have := mul_le_mul_of_nonneg_right hc hM4
      simp only [mul_assoc] at this ⊢
      linarith
    have hn1 : 1 ≤ dpfbXB N k (2 ^ lg) (2 ^ lU * sc eU N) S2 * (4 / M) * Real.log (2 * N) + 2 := by
      have : 0 ≤ dpfbXB N k (2 ^ lg) (2 ^ lU * sc eU N) S2 * (4 / M) * Real.log (2 * N) :=
        mul_nonneg (mul_nonneg hXB0 (div_nonneg (by norm_num) hM0.le)) hlog2
      linarith
    exact hL' _ hn1 hBu (hnumB' hB).1 (hnumB' hB).2

end ChaosF.Proofs

end
