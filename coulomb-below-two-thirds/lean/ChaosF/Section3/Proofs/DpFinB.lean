module

public import ChaosF.Section3.Proofs.DpFinA

/-! # Part F, Section 3: one triple `(lg, lf, lU)` of `displaced_recipients` (prefix `dpfb_`)

`dpfb_D2`: the bound `2^lg ≤ 2 (2^lf)^2 (2^lU sc eU N)^3` from two separated partner families (`dp_two`).
`dpfb_triple`: for the recipients `R` of one triple, with the counts of `dp_countA` (case A) and `dp_countB`
(case B) and the instance of `dp_list`, `#R ≤ k · N^(-eP/20000)`. The counts and the numerics enter as
hypotheses; `DpFinC` supplies them. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

/-- The threshold `X` of the case-A count of `dp_countA` (with `C` the constant of `ReachStmt`). -/
noncomputable def dpfbXA (Ca : ℝ) (m' : ℕ) (N : ℕ) (k F : ℝ) : ℝ :=
  Ca * logScale N ^ m' * k * max 1 (sc (2 * cStar * eP) N / F)

/-- The threshold `X` of the case-B count of `dp_countB`, with `mrv` the size `m_r` of the partner sets. -/
noncomputable def dpfbXB (N : ℕ) (k G W S2 : ℝ) : ℝ :=
  k * (G * sc ed0 N * min 1 W / S2) * max 1 W * sc (-(1 / 2000) * eP) N

/-- The two dyadic families of `dp_two` force `D'' ≤ 2 sc eH N`, i.e. `2^lg ≤ 2 (2^lf)^2 (2^lU sc eU N)^3`. -/
theorem dpfb_D2 {N : ℕ} (hN : 2 ≤ N) {D : Block N} {H : Entries N} {j : Fin N} {uj : ℝ}
    {lg lf lU : ℕ} {M : ℝ} {Pn : Finset (Fin N)} {τ : Fin N → ℝ}
    (hP : DpPartners D H j uj lg lf lU (sc eb N) M Pn τ) (hM : 0 < M)
    (huj : uj ∈ Icc 0 D.tf) (htf : D.tf ≤ 2 * sc eH N)
    (h2 : ∃ A₁ A₂ : Finset (Fin N), A₁ ⊆ Pn ∧ A₂ ⊆ Pn ∧ M / 4 ≤ (A₁.card : ℝ) ∧ M / 4 ≤ (A₂.card : ℝ) ∧
      ∀ i₁ ∈ A₁, ∀ i₂ ∈ A₂, τ i₁ + sc eH N * 2 ^ lg / (((2 : ℝ) ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3) ≤ τ i₂) :
    (2 : ℝ) ^ lg ≤ 2 * ((2 : ℝ) ^ lf) ^ 2 * ((2 : ℝ) ^ lU * sc eU N) ^ 3 := by
  obtain ⟨A₁, A₂, hA₁, hA₂, h1, h2', hsep⟩ := h2
  have hpos1 : 0 < A₁.card := by
    have : (0 : ℝ) < A₁.card := lt_of_lt_of_le (by linarith) h1
    exact_mod_cast this
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hpos1
  have hpos2 : 0 < A₂.card := by
    have : (0 : ℝ) < A₂.card := lt_of_lt_of_le (by linarith) h2'
    exact_mod_cast this
  obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp hpos2
  have hτ1 := hP.time i₁ (hA₁ hi₁)
  have hτ2 := hP.time i₂ (hA₂ hi₂)
  have hsepij := hsep i₁ hi₁ i₂ hi₂
  have hH : 0 < sc eH N := dps_sc_pos hN eH
  have hD : sc eH N * 2 ^ lg / (((2 : ℝ) ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3) ≤ 2 * sc eH N := by
    have h1' : τ i₂ ≤ uj := hτ2.2
    have h2'' : 0 ≤ τ i₁ := hτ1.1
    have h3 : uj ≤ D.tf := huj.2
    linarith
  have hFU : (0 : ℝ) < ((2 : ℝ) ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3 := by
    have : 0 < sc eU N := dps_sc_pos hN eU
    positivity
  rw [mul_div_assoc] at hD
  have hq : 2 ^ lg / (((2 : ℝ) ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3) ≤ 2 := by
    have := (mul_le_mul_iff_of_pos_left hH).mp (by linarith [hD] : sc eH N * (2 ^ lg / (((2 : ℝ) ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3)) ≤ sc eH N * 2)
    exact this
  rw [div_le_iff₀ hFU] at hq
  have e : ((2 : ℝ) ^ lf) ^ 2 = ((2 : ℝ) ^ lf) ^ 2 := rfl
  nlinarith [hq]

/-- **One triple.** For the recipients `R` of one triple (with partner sets `Pn`), given the counts of
`dp_countA` and `dp_countB` and the instance of `dp_list`, the number of recipients is at most `k N^(-eP/20000)`. -/
theorem dpfb_triple {N : ℕ} (hN : 2 ≤ N)
    (N₀ : ℕ) (hN₀ : N₀ ≤ N)
    (hmr : ∀ N' : ℕ, N₀ ≤ N' → 2 ≤ N' → ∀ β' : ℝ, BetaRange β' → ∀ (lf lg lU : ℕ) (S2 : ℝ),
      S2 = sc (β' - 1) N' →
      (2 : ℝ) ^ lf * 2 ^ lg * min 1 ((2 : ℝ) ^ lU * sc eU N') ≤ sc (xiStar * eP) N' →
      (2 : ℝ) ^ lg ≤ 2 * ((2 : ℝ) ^ lf) ^ 2 * ((2 : ℝ) ^ lU * sc eU N') ^ 3 →
      2 ^ lf * sc ed0 N' ≤ sc (eD EStar) N' → 2 ^ lg * sc ed0 N' ≤ sc (eD EStar) N' →
      sc (19 / 10 * eP) N' ≤ 2 ^ lg * sc ed0 N' * min 1 (2 ^ lU * sc eU N') / S2 ∧
        2 ^ lg * sc ed0 N' * min 1 (2 ^ lU * sc eU N') / S2 ≤ sc (6 * eP) N') (β : ℝ) (hβ : BetaRange β) (k Ca : ℝ) (m' : ℕ)
    (hk : likelihoodScale N ≤ k) (hCa : 0 ≤ Ca) (lf lg lU : ℕ)
    (R : Finset (Fin N)) (Pn : Fin N → Finset (Fin N)) (M a y D2 S2 : ℝ)
    (hM0 : 0 < M) (hS2 : S2 = sc (β - 1) N)
    (hlf : 2 ^ lf * sc ed0 N ≤ sc (eD EStar) N) (hlg : 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N)
    (hD2 : (2 : ℝ) ^ lg ≤ 2 * ((2 : ℝ) ^ lf) ^ 2 * ((2 : ℝ) ^ lU * sc eU N) ^ 3)
    (hcntA : sc (xiStar * eP) N ≤ 2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) →
      ((R.biUnion Pn).card : ℝ) ≤ dpfbXA Ca m' N k (2 ^ lf))
    (hcntB : 2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) ≤ sc (xiStar * eP) N →
      sc (19 / 10 * eP) N ≤ 2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / S2 →
      2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / S2 ≤ sc (6 * eP) N →
      ((R.biUnion Pn).card : ℝ) ≤ dpfbXB N k (2 ^ lg) (2 ^ lU * sc eU N) S2)
    (hL : ∀ n : ℝ, 1 ≤ n → ((R.biUnion Pn).card : ℝ) * (4 / M) * Real.log (2 * N) + 2 ≤ n →
      dpfaQ1 N a n → dpfaQ2 N (2 ^ lU * sc eU N) y D2 n →
      (R.card : ℝ) ≤ 1 * likelihoodScale N * sc (-(1 / 10000) * eP) N)
    (hnumA : sc (xiStar * eP) N ≤ 2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) →
      dpfaQ1 N a (dpfbXA Ca m' N k (2 ^ lf) * (4 / M) * Real.log (2 * N) + 2) ∧
        dpfaQ2 N (2 ^ lU * sc eU N) y D2 (dpfbXA Ca m' N k (2 ^ lf) * (4 / M) * Real.log (2 * N) + 2))
    (hnumB : 2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) ≤ sc (xiStar * eP) N →
      dpfaQ1 N a (dpfbXB N k (2 ^ lg) (2 ^ lU * sc eU N) S2 * (4 / M) * Real.log (2 * N) + 2) ∧
        dpfaQ2 N (2 ^ lU * sc eU N) y D2
          (dpfbXB N k (2 ^ lg) (2 ^ lU * sc eU N) S2 * (4 / M) * Real.log (2 * N) + 2)) :
    (R.card : ℝ) ≤ k * sc (-(1 / 20000) * eP) N := by
  have hL1 : (1 : ℝ) ≤ logScale N := dpc_logScale_ge hN
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog2 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hM4 : 0 ≤ (4 / M) * Real.log (2 * N) := mul_nonneg (div_nonneg (by norm_num) hM0.le) hlog2
  have hp : 0 < likelihoodScale N := by unfold likelihoodScale; positivity
  have hk0 : 0 ≤ k := le_trans hp.le hk
  have hscN : 0 ≤ sc (-(1 / 10000) * eP) N := by
    unfold sc; exact Real.rpow_nonneg hNpos.le _
  have hmax1 : ∀ x : ℝ, 0 ≤ max 1 x := fun x => le_max_of_le_left zero_le_one
  have hLpow : 0 ≤ logScale N ^ m' := pow_nonneg (by linarith) _
  have hfin : (R.card : ℝ) ≤ likelihoodScale N * sc (-(1 / 10000) * eP) N →
      (R.card : ℝ) ≤ k * sc (-(1 / 20000) * eP) N := by
    intro h
    have hmono : sc (-(1 / 10000) * eP) N ≤ sc (-(1 / 20000) * eP) N :=
      dps_sc_mono (by omega) (by linarith [dps_eP_pos])
    have h1 : likelihoodScale N * sc (-(1 / 10000) * eP) N ≤ k * sc (-(1 / 20000) * eP) N :=
      mul_le_mul hk hmono hscN hk0
    linarith
  apply hfin
  rcases le_total (sc (xiStar * eP) N) (2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N)) with hA | hB
  · -- case A
    have hc := hcntA hA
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
    have hq := hL _ hn1 hBu (hnumA hA).1 (hnumA hA).2
    rw [one_mul] at hq
    exact hq
  · -- case B
    obtain ⟨h1, h2⟩ := hmr N hN₀ hN β hβ lf lg lU S2 hS2 hB hD2 hlf hlg
    have hc := hcntB hB h1 h2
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
    have hq := hL _ hn1 hBu (hnumB hB).1 (hnumB hB).2
    rw [one_mul] at hq
    exact hq

end ChaosF.Proofs

end
