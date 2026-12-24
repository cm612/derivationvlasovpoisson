module

public import ChaosF.Section3.Proofs.SparseDhigh1

/-! # Part F, Section 3: the high part of the sparse sum, second part (splitting into (a), (b), (c))

`shHigh` is split pointwise by `sh_real_split` into the far pairs (a), the fast pairs (b) and the
rest (c). Parts (a) and (b) are bounded integrally here (`sh_A_bound`, `sh_B_bound`); part (c) is
the integral `shCpart`, bounded in the next files. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- Part (c) of the high sum: the pairs with `K ≤ R`, `K < u`, not far (`H W_r/2 > d`) and `|Δv| < R_0`. -/
noncomputable def shCpart (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf R : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
      pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j) ∧
      ¬ (P.H * P.Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖) ∧ ‖(γ t i).2 - (γ t j).2‖ < P.R0 N),
    pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j

/-- Pointwise split of one high pair (with `i < j`, `K ≤ R`, `K < u` already used by the caller): the three
indicator terms of `sh_real_split`. -/
lemma sh_pair_split (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε H Wr R0 K : ℝ} (hε : 0 < ε) (hH : 0 < H) (hWr : 0 < Wr)
    (hR0 : 0 < R0) (hK : Wr ≤ K) (Z : Config N) (i j : Fin N) :
    pairF ζ ε Z i j / K ≤
      (if H * Wr / 2 ≤ ‖(Z i).1 - (Z j).1‖ then 32 * charge N / (H ^ 2 * Wr ^ 3) else 0) +
      (if R0 ≤ ‖(Z i).2 - (Z j).2‖ then pairF ζ ε Z i j * ‖(Z i).2 - (Z j).2‖ / (Wr * R0) else 0) +
      (if ¬ (H * Wr / 2 ≤ ‖(Z i).1 - (Z j).1‖) ∧ ‖(Z i).2 - (Z j).2‖ < R0 then pairF ζ ε Z i j / K else 0) :=
  sh_real_split Wr H R0 K _ _ _ _ hWr hH hR0 (mul_nonneg (st_charge_nonneg N) (norm_nonneg _))
    (st_charge_nonneg N) (norm_nonneg _) hK
    (fun ρ hρ hd => sh_far ζ hζ hε Z i j hρ hd)

/-- The sum of the three indicator terms bounds the pair term, for every pair of `A` (sum form). -/
lemma sh_pair_pt (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε H Wr R0 R : ℝ} (hε : 0 < ε) (hH : 0 < H) (hWr : 0 < Wr)
    (hR0 : 0 < R0) (Z : Config N) (i j : Fin N) (K U : ℝ) (hK : Wr ≤ K) :
    (if i < j ∧ K ≤ R ∧ K < U then pairF ζ ε Z i j / K else 0) ≤
      (if i < j ∧ H * Wr / 2 ≤ ‖(Z i).1 - (Z j).1‖ then 32 * charge N / (H ^ 2 * Wr ^ 3) else 0) +
      (if i < j ∧ R0 ≤ ‖(Z i).2 - (Z j).2‖ then pairF ζ ε Z i j * ‖(Z i).2 - (Z j).2‖ / (Wr * R0) else 0) +
      (if i < j ∧ K ≤ R ∧ K < U ∧ ¬ (H * Wr / 2 ≤ ‖(Z i).1 - (Z j).1‖) ∧ ‖(Z i).2 - (Z j).2‖ < R0 then
        pairF ζ ε Z i j / K else 0) := by
  have hcN := st_charge_nonneg N
  have hFn : 0 ≤ pairF ζ ε Z i j := mul_nonneg hcN (norm_nonneg _)
  by_cases hQ : i < j ∧ K ≤ R ∧ K < U
  · obtain ⟨hij, hKR, hKU⟩ := hQ
    have hs := sh_pair_split ζ hζ hε hH hWr hR0 hK Z i j
    rw [if_pos ⟨hij, hKR, hKU⟩]
    simp only [hij, true_and, hKR, hKU]
    exact hs
  · rw [if_neg hQ]
    have h1 : 0 ≤ (if i < j ∧ H * Wr / 2 ≤ ‖(Z i).1 - (Z j).1‖ then 32 * charge N / (H ^ 2 * Wr ^ 3) else 0) := by
      split_ifs
      · exact div_nonneg (mul_nonneg (by norm_num) hcN) (mul_pos (pow_pos hH 2) (pow_pos hWr 3)).le
      · exact le_rfl
    have h2 : 0 ≤ (if i < j ∧ R0 ≤ ‖(Z i).2 - (Z j).2‖ then pairF ζ ε Z i j * ‖(Z i).2 - (Z j).2‖ / (Wr * R0) else 0) := by
      split_ifs
      · exact div_nonneg (mul_nonneg hFn (norm_nonneg _)) (mul_pos hWr hR0).le
      · exact le_rfl
    have h3 : 0 ≤ (if i < j ∧ K ≤ R ∧ K < U ∧ ¬ (H * Wr / 2 ≤ ‖(Z i).1 - (Z j).1‖) ∧ ‖(Z i).2 - (Z j).2‖ < R0 then
        pairF ζ ε Z i j / K else 0) := by
      split_ifs
      · exact div_nonneg hFn (le_trans hWr.le hK)
      · exact le_rfl
    linarith

/-- The part (b) integral: `∫ ∑∑ [R_0 ≤ |Δv|] F|Δv|/(W_r R_0) ≤ C₀ L^m k N^{-ν}`. -/
lemma sh_B_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {P : Params} {A : Finset (Fin N)} {entry : Fin N → ℝ}
    {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} {tf C₀ c C₁ : ℝ} {m : ℕ} (hN : 2 ≤ N) (hc : 0 ≤ c) (hν : 0 ≤ P.ν)
    (hA : P.Admissible N c C₁ m) (hC₀ : 0 ≤ C₀) (hL0 : 0 ≤ logScale N)
    (G : Given ζ P A entry γ f tf C₀ m) (htf : tf ∈ Icc (0 : ℝ) (2 * P.H)) :
    ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A,
      (if i < j ∧ P.R0 N ≤ ‖(γ t i).2 - (γ t j).2‖ then pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ / (P.Wr * P.R0 N)
        else 0) ≤ C₀ * logScale N ^ m * P.k * (N : ℝ) ^ (-P.ν) := by
  have hε : 0 < P.ε := hA.pos.2.2.1
  have hWr : 0 < P.Wr := hA.pos.2.2.2.2.1
  have hW : 0 < P.W := hA.pos.2.2.2.2.2
  have hk0 : 0 ≤ P.k := by linarith [hA.pos.2.1]
  have hWR : P.W ≤ P.R0 N := sh_W_le_R0 P N hN hc hν hA
  have hR0 : 0 < P.R0 N := sn_R0_pos P N hN hA.pos.1 (by linarith [hA.pos.2.1]) hW hWr
  have hb := (sh_b_int hζ.smooth.continuousOn hε G.system htf.1 P.Wr P.W (P.R0 N) hWR hR0 hWr).2
  have hf := G.fast
  have hS : 0 ≤ charge N / P.ε := div_nonneg (st_charge_nonneg N) hε.le
  have hsq : Real.sqrt (charge N / P.ε) ^ 2 = charge N / P.ε := Real.sq_sqrt hS
  have hsn := sn_6a P N hN hA
  rw [hsq] at hsn
  have hpos : 0 ≤ 1 / (P.Wr * P.R0 N) := (one_div_pos.2 (mul_pos hWr hR0)).le
  have hC : 0 ≤ C₀ * logScale N ^ m * P.k := mul_nonneg (mul_nonneg hC₀ (pow_nonneg hL0 m)) hk0
  calc _ ≤ _ := hb
    _ ≤ (1 / (P.Wr * P.R0 N)) * (C₀ * logScale N ^ m * P.k ^ 2 * (charge N / P.ε)) :=
        mul_le_mul_of_nonneg_left hf hpos
    _ = (C₀ * logScale N ^ m * P.k) * (charge N / P.ε * P.k / (P.Wr * P.R0 N)) := by ring
    _ ≤ (C₀ * logScale N ^ m * P.k) * (N : ℝ) ^ (-P.ν) := mul_le_mul_of_nonneg_left hsn hC

/-- **Splitting of `shHigh`**: the high part is at most the far bound `64 k N^{-ν}`, plus the fast bound
`C₀ L^m k N^{-ν}`, plus the part (c) `shCpart`. The integrability of the two integrands is a hypothesis
(to be discharged from the measurability of the levels). -/
theorem sh_split_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {P : Params} {A : Finset (Fin N)} {entry : Fin N → ℝ}
    {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} {tf C₀ cA C₁ : ℝ} {m : ℕ} (hN : 4 ≤ N) (hcA : 0 ≤ cA) (hν : 0 ≤ P.ν)
    (hA : P.Admissible N cA C₁ m) (hC₀ : 0 ≤ C₀) (hL0 : 0 ≤ logScale N)
    (G : Given ζ P A entry γ f tf C₀ m) (htf : tf ∈ Icc (0 : ℝ) (2 * P.H)) (R : ℝ)
    (hI : IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
        pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j)), pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j)
      volume 0 tf)
    (hC : IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
        pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j) ∧
        ¬ (P.H * P.Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖) ∧ ‖(γ t i).2 - (γ t j).2‖ < P.R0 N),
        pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j) volume 0 tf) :
    shHigh ζ P A entry γ tf R ≤
      64 * P.k * (N : ℝ) ^ (-P.ν) + C₀ * logScale N ^ m * P.k * (N : ℝ) ^ (-P.ν) + shCpart ζ P A entry γ tf R := by
  have hN2 : 2 ≤ N := by omega
  have hWr : 0 < P.Wr := hA.pos.2.2.2.2.1
  have hH : 0 < P.H := hA.pos.2.2.2.1
  have hW : 0 < P.W := hA.pos.2.2.2.2.2
  have hε : 0 < P.ε := hA.pos.2.2.1
  have hk0 : 0 ≤ P.k := by linarith [hA.pos.2.1]
  have hR0 : 0 < P.R0 N := sn_R0_pos P N hN2 hA.pos.1 (by linarith [hA.pos.2.1]) hW hWr
  have hR1 : 0 < P.R1 N := R1_pos (N := N) P hN2 hW
  have hWR : P.W ≤ P.R0 N := sh_W_le_R0 P N hN2 hcA hν hA
  have h0 : 0 ≤ tf := htf.1
  have hsys := G.system
  have hAI : IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A, (if i < j ∧ P.H * P.Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖
      then 32 * charge N / (P.H ^ 2 * P.Wr ^ 3) else 0)) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).2
      (sh_Ua_int hsys (P.H * P.Wr / 2) (32 * charge N / (P.H ^ 2 * P.Wr ^ 3)))
  have hBI : IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A, (if i < j ∧ P.R0 N ≤ ‖(γ t i).2 - (γ t j).2‖
      then pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ / (P.Wr * P.R0 N) else 0)) volume 0 tf :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h0).2
      (sh_b_int hζ.smooth.continuousOn hε hsys h0 P.Wr P.W (P.R0 N) hWR hR0 hWr).1
  unfold shHigh
  simp only [Finset.sum_filter] at hI hC ⊢
  have hpt : ∀ t ∈ Icc (0 : ℝ) tf,
      (∑ i ∈ A, ∑ j ∈ A, (if i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
          pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j) then
        pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j else 0)) ≤
      (∑ i ∈ A, ∑ j ∈ A, (if i < j ∧ P.H * P.Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖
          then 32 * charge N / (P.H ^ 2 * P.Wr ^ 3) else 0)) +
      (∑ i ∈ A, ∑ j ∈ A, (if i < j ∧ P.R0 N ≤ ‖(γ t i).2 - (γ t j).2‖
          then pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ / (P.Wr * P.R0 N) else 0)) +
      (∑ i ∈ A, ∑ j ∈ A, (if i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
          pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j) ∧
          ¬ (P.H * P.Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖) ∧ ‖(γ t i).2 - (γ t j).2‖ < P.R0 N then
        pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j else 0)) := by
    intro t _
    have hK : ∀ i j : Fin N, P.Wr ≤ pairLevel P A entry γ t i j := by
      intro i j
      unfold pairLevel
      exact le_min (sl_ge P A entry γ t _ hWr hH hR1) (sl_ge P A entry γ t _ hWr hH hR1)
    calc _ ≤ ∑ i ∈ A, ∑ j ∈ A, ((if i < j ∧ P.H * P.Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖
          then 32 * charge N / (P.H ^ 2 * P.Wr ^ 3) else 0) +
        (if i < j ∧ P.R0 N ≤ ‖(γ t i).2 - (γ t j).2‖
          then pairF ζ P.ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ / (P.Wr * P.R0 N) else 0) +
        (if i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
          pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j) ∧
          ¬ (P.H * P.Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖) ∧ ‖(γ t i).2 - (γ t j).2‖ < P.R0 N then
        pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j else 0)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            sh_pair_pt ζ hζ hε hH hWr hR0 (γ t) i j _ _ (hK i j)
      _ = _ := by simp only [Finset.sum_add_distrib]
  have hint := intervalIntegral.integral_mono_on h0 hI ((hAI.add hBI).add hC) hpt
  rw [intervalIntegral.integral_add (hAI.add hBI) hC, intervalIntegral.integral_add hAI hBI] at hint
  have hcard : (A.card : ℝ) ≤ P.k := G.card
  have hA' := sh_a_bound hsys P.H P.Wr P.k (charge N) ((N : ℝ) ^ (-P.ν)) hH hWr (st_charge_nonneg N) hk0 hcard
    hA.spatial h0 htf.2
  have hB' := sh_B_bound hζ hN2 hcA hν hA hC₀ hL0 G htf
  unfold shCpart
  simp only [Finset.sum_filter]
  linarith

end ChaosF.Proofs
