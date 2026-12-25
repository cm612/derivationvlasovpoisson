module

public import ChaosF.Section4.Proofs.PrcCell
public import ChaosF.Section4.Proofs.PrcNearAlg

/-! # Part F, Section 4: dyadic cells for the near prices (`S:prices`)

Deterministic statements on a fixed configuration `Z`, given the covering properties of `Z`
(`PrcPairAt`, `PrcTripleAt` of `PrcCell`, at fixed constants).  Each lemma is the generic cell
theorem of `PrcCell` (`prc_cell_pairs_bad`, `prc_cell_triples_bad`, `prc_cell_sum_pairs`,
`prc_cell_sum_triples`) applied to the scales of the step, with the algebra of `PrcNearAlg`.
Constants and thresholds are uniform in `N`, the step, `Z` and the cut `D₀`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF

/-- **Bad pairs.**  Outside a set `D₁` of size `K L^k p`, the pairs of labels off `D₀ ∪ D₁` with
`pb²/pu` above `h/p` or `pb/pu` above `N^{-9000η}` do not exist. -/
theorem prc_near_pairs_bad (C : ℝ) (m : ℕ) : ∃ K : ℝ, 0 < K ∧ ∃ k : ℕ, ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → ∀ (T : ℝ) (I : Step N) (E : Env) (back : Bool) (Z : Config N) (D₀ : Finset (Fin N)),
      I.Scales → I.InTime T → E.β ≤ 1 → PrcPairAt E I back Z C m →
      (∀ i, i ∉ D₀ → ‖(Z i).2‖ ≤ logScale N ^ 2) →
      ∃ D₁ : Finset (Fin N), (D₁.card : ℝ) ≤ K * logScale N ^ k * likelihoodScale N ∧
        ∀ i j : Fin N, i ∉ D₀ ∪ D₁ → j ∉ D₀ ∪ D₁ → i ≠ j → I.near E back (Z i) (Z j) →
          I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) ≤ I.h / likelihoodScale N ∧
          I.pb E back (Z i) (Z j) / I.pu E back (Z i) (Z j) ≤ powScale (-9000) N := by
  obtain ⟨N₁, hN₁⟩ := prc_L_sq_sch1_small
  obtain ⟨Np, hNp⟩ := prc_p_large
  refine ⟨1 + 2064 * |C|, by positivity, m + 4, N₁ + Np + 2,
    fun N hN T I E back Z D₀ hI hIT hβ hcov hsp => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hsmall := hN₁ N (by omega)
  have hp2 := hNp N (by omega)
  have hL1 : 1 ≤ logScale N := prc_logScale_ge_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hs : PrcCellScales E I := prc_cell_scales_of hN2 hsmall hβ hI hIT.order
  obtain ⟨-, hh0, -, hhsch, -, hdP, -, -⟩ := prc_sc_facts hN2 (h := I.h) (d := I.d) hI
  have hC := prc_pairAt_abs hL0 hp0 hh0.le hcov
  have hbad : ∀ r u : ℝ, PrcAdm E I I.h r u →
      (I.h / likelihoodScale N < (charge N / (r * u)) ^ 2 / u ∨
        powScale (-9000) N < charge N / (r * u) / u) →
      (N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4) ≤ 2 * logScale N ^ 2 * likelihoodScale N := by
    intro r u hadm hb
    obtain ⟨hr1, -, hru, hu2⟩ := hadm
    have hr : 0 < r := lt_of_lt_of_le (prc_eps_pos hN2 E) hr1
    have hu : 0 < u := lt_of_lt_of_le (div_pos hr hh0) hru
    exact prc_near_pair_alg hN1 hh0 hr hu hu2 hL1 (by linarith) (prc_h_le_s2 hN1 hhsch) hb
  obtain ⟨D₁, hcard, hD⟩ := prc_cell_pairs_bad hs (abs_nonneg C) hC
    (fun r u => I.h / likelihoodScale N < (charge N / (r * u)) ^ 2 / u ∨
      powScale (-9000) N < charge N / (r * u) / u)
    (2 * logScale N ^ 2 * likelihoodScale N) hbad
  refine ⟨D₁, ?_, ?_⟩
  · have hX0 : 0 ≤ 2 * logScale N ^ 2 * likelihoodScale N := by positivity
    rw [abs_of_nonneg hX0] at hcard
    have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
    have hkey : likelihoodScale N ≤ logScale N ^ 2 * likelihoodScale N :=
      le_mul_of_one_le_left hp0 hL2
    have hA : 64 * (2 * logScale N ^ 2 * likelihoodScale N) + likelihoodScale N ≤
        129 * (logScale N ^ 2 * likelihoodScale N) := by linarith
    have hB := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ |C| * logScale N ^ m)
    have hB' := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 16 * logScale N ^ 2)
    have hXX : 0 ≤ |C| * (logScale N ^ (m + 4) * likelihoodScale N) := by positivity
    have hYY : 0 ≤ logScale N ^ (m + 4) * likelihoodScale N := by positivity
    have e : 16 * logScale N ^ 2 * (|C| * logScale N ^ m * (129 * (logScale N ^ 2 * likelihoodScale N)))
        = 2064 * (|C| * (logScale N ^ (m + 4) * likelihoodScale N)) := by ring
    have e2 : (1 + 2064 * |C|) * logScale N ^ (m + 4) * likelihoodScale N
        = 2064 * (|C| * (logScale N ^ (m + 4) * likelihoodScale N)) + logScale N ^ (m + 4) * likelihoodScale N := by
      ring
    rw [e2]
    linarith
  · intro i j hi hj hij hn
    have hi0 : i ∉ D₀ := fun h => hi (Finset.mem_union_left _ h)
    have hj0 : j ∉ D₀ := fun h => hj (Finset.mem_union_left _ h)
    have hi1 : i ∉ D₁ := fun h => hi (Finset.mem_union_right _ h)
    have hj1 : j ∉ D₁ := fun h => hj (Finset.mem_union_right _ h)
    have hpr : I.pr E back (Z i) (Z j) ≤ I.h := le_trans hn hdP
    have hb := hD i j hi1 hj1 hij (hsp i hi0) (hsp j hj0) hpr
    simp only [not_or, not_lt] at hb
    unfold Step.pb
    exact hb

/-- **Sum over the remaining pairs.** -/
theorem prc_near_sum_pairs (C : ℝ) (m : ℕ) : ∃ K : ℝ, 0 < K ∧ ∃ k : ℕ, ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → ∀ (T : ℝ) (I : Step N) (E : Env) (back : Bool) (Z : Config N)
      (S : Finset (Fin N)) (Λ₀ : ℝ), I.Scales → I.InTime T → E.β ≤ 1 → PrcPairAt E I back Z C m →
      0 ≤ Λ₀ → (∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2) →
      (∀ i ∈ S, (((S.erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ) ≤ Λ₀) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z i) (Z j) →
        I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) ≤ I.h / likelihoodScale N) →
      ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => I.near E back (Z i) (Z j)),
          I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) ≤ K * Λ₀ * logScale N ^ k * I.h := by
  obtain ⟨N₁, hN₁⟩ := prc_L_sq_sch1_small
  obtain ⟨Np, hNp⟩ := prc_p_large
  refine ⟨2 * 10 ^ 6 * |C| + 1, by positivity, m + 4, N₁ + Np + 2,
    fun N hN T I E back Z S Λ₀ hI hIT hβ hcov hΛ hsp hdeg hp => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hsmall := hN₁ N (by omega)
  have hp2 := hNp N (by omega)
  have hL1 : 1 ≤ logScale N := prc_logScale_ge_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hs : PrcCellScales E I := prc_cell_scales_of hN2 hsmall hβ hI hIT.order
  obtain ⟨-, hh0, -, -, -, hdP, -, -⟩ := prc_sc_facts hN2 (h := I.h) (d := I.d) hI
  have hC := prc_pairAt_abs hL0 hp0 hh0.le hcov
  have hX : ∀ r u : ℝ, PrcAdm E I I.h r u →
      (charge N / (r * u)) ^ 2 / u * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4)) ≤ 2 * logScale N ^ 2 * I.h := by
    intro r u hadm
    obtain ⟨hr1, -, hru, hu2⟩ := hadm
    have hr : 0 < r := lt_of_lt_of_le (prc_eps_pos hN2 E) hr1
    have hu : 0 < u := lt_of_lt_of_le (div_pos hr hh0) hru
    rw [prc_near_pair_hX hN1 hr hu]
    nlinarith
  have hpp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z i) (Z j) →
      I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) * likelihoodScale N ≤ 2 * logScale N ^ 2 * I.h := by
    intro i hi j hj hij hn
    calc I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) * likelihoodScale N
        ≤ I.h / likelihoodScale N * likelihoodScale N :=
          mul_le_mul_of_nonneg_right (hp i hi j hj hij hn) hp0
      _ = I.h := div_mul_cancel₀ _ (by linarith)
      _ ≤ 2 * logScale N ^ 2 * I.h := le_mul_of_one_le_left hh0.le (by linarith [one_le_pow₀ (n := 2) hL1])
  have H := prc_cell_sum_pairs hs (abs_nonneg C) hC hdP S Λ₀ (2 * logScale N ^ 2 * I.h) hΛ
    (by positivity) hsp hdeg hX hpp
  have hnn : 0 ≤ Λ₀ * logScale N ^ (m + 4) * I.h := by positivity
  have e : (2 * 10 ^ 6 * |C| + 1) * Λ₀ * logScale N ^ (m + 4) * I.h
      = 10 ^ 6 * |C| * Λ₀ * logScale N ^ (m + 2) * (2 * logScale N ^ 2 * I.h)
        + Λ₀ * logScale N ^ (m + 4) * I.h := by ring
  linarith

/-- **Bad triples.**  Outside a set `D₁` of size `K L^k p h/sc`, the triples of labels off
`D₀ ∪ D₁` with `pr(i,j)` near and `pr(i,l) ≤ d` satisfy the two bounds. -/
theorem prc_near_triples_bad (C : ℝ) (m : ℕ) : ∃ K : ℝ, 0 < K ∧ ∃ k : ℕ, ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → ∀ (T : ℝ) (I : Step N) (E : Env) (back : Bool) (Z : Config N) (D₀ : Finset (Fin N)),
      I.Scales → I.InTime T → E.β ≤ 1 → PrcTripleAt E I back Z C m →
      (∀ i, i ∉ D₀ → ‖(Z i).2‖ ≤ logScale N ^ 2) →
      ∃ D₁ : Finset (Fin N), (D₁.card : ℝ) ≤ K * logScale N ^ k * (likelihoodScale N * (I.h / scH N)) ∧
        ∀ i j l : Fin N, i ∉ D₀ ∪ D₁ → j ∉ D₀ ∪ D₁ → l ∉ D₀ ∪ D₁ → i ≠ j → i ≠ l → j ≠ l →
          I.near E back (Z i) (Z j) → I.pr E back (Z i) (Z l) ≤ I.d →
          I.h * I.pb E back (Z i) (Z l) / I.pr E back (Z i) (Z j) ≤ powScale (-9000) N ∧
          I.h * I.pb E back (Z i) (Z j) * I.pb E back (Z i) (Z l) / I.pr E back (Z i) (Z j) * likelihoodScale N
            ≤ K * (I.h * Real.sqrt (N * I.h ^ 3)) := by
  obtain ⟨N₁, hN₁⟩ := prc_L_sq_sch1_small
  obtain ⟨Np, hNp⟩ := prc_p_large
  refine ⟨1 + 256 * (2 ^ 18 + 1) * |C|, by positivity, m + 16, N₁ + Np + 2,
    fun N hN T I E back Z D₀ hI hIT hβ hcov hsp => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hsmall := hN₁ N (by omega)
  have hp2 := hNp N (by omega)
  have hL1 : 1 ≤ logScale N := prc_logScale_ge_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hpos : 0 < likelihoodScale N := by linarith
  have hs : PrcCellScales E I := prc_cell_scales_of hN2 hsmall hβ hI hIT.order
  obtain ⟨hd0, hh0, hsc1, hhs1, hdh, hdP, hdPd, -⟩ := prc_sc_facts hN2 (h := I.h) (d := I.d) hI
  have hscpos : 0 < scH N := prc_powScale_pos _ hN1
  have hratio : 1 ≤ I.h / scH N := (one_le_div hscpos).2 hsc1
  have hC := prc_tripleAt_abs hL0 hp0 hh0.le hcov
  have hpT := prc_pT_bound hN1 hh0.le hhs1
  have hsT := prc_sT hN1
  have hTpos : 0 < powScale 18000 N := prc_powScale_pos _ hN1
  have hspos : 0 < powScale (-9000) N := prc_powScale_pos _ hN1
  have hR0 : 0 ≤ I.h / scH N := by linarith
  have hbad : ∀ r u r' u' : ℝ, PrcAdm E I I.h r u → PrcAdm E I I.d r' u' →
      (powScale (-9000) N < I.h * (charge N / (r' * u')) / r ∨
        I.h * Real.sqrt (N * I.h ^ 3) / likelihoodScale N <
          I.h * (charge N / (r * u)) * (charge N / (r' * u')) / r) →
      (N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4)) ≤
        64 * logScale N ^ 12 * (I.h / scH N) * likelihoodScale N := by
    intro r u r' u' hadm hadm' hb
    obtain ⟨hr1, -, hru, hu2⟩ := hadm
    obtain ⟨hr1', hr'd, hru', hu2'⟩ := hadm'
    have hr : 0 < r := lt_of_lt_of_le (prc_eps_pos hN2 E) hr1
    have hr' : 0 < r' := lt_of_lt_of_le (prc_eps_pos hN2 E) hr1'
    have hu : 0 < u := lt_of_lt_of_le (div_pos hr hh0) hru
    have hu' : 0 < u' := lt_of_lt_of_le (div_pos hr' hh0) hru'
    rcases hb with hb1 | hb2
    · exact prc_near_tri_bad1_alg hN1 hh0 hscpos hL1 hp0 hr hu hr' hu' hu2 hu2' hspos hsT hTpos hpT hb1
    · have hdF : 0 < dPlus I.h N := prc_dPlus_pos hN1 hh0
      have hr'd' : r' ≤ dPlus I.h N := hr'd.trans hdPd
      have hb' : (N : ℝ) * I.h ^ 3 * dPlus I.h N <
          I.h * (charge N / (r * u)) * (charge N / (r' * u')) / r * likelihoodScale N := by
        rw [prc_nh3_dPlus hN1 hh0]
        exact (div_lt_iff₀ hpos).1 hb2
      have hD := prc_D3_alg hN1 hh0 hL1 hp0 hr hu hr' hu' hdF hr'd' hu2 hu2' hb'
      have h1 : likelihoodScale N ≤ (I.h / scH N) * likelihoodScale N := le_mul_of_one_le_left hp0 hratio
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 64 * logScale N ^ 12)
      nlinarith
  obtain ⟨D₁, hcard, hD⟩ := prc_cell_triples_bad hs (abs_nonneg C) hC I.d hdh
    (fun r u r' u' => powScale (-9000) N < I.h * (charge N / (r' * u')) / r ∨
      I.h * Real.sqrt (N * I.h ^ 3) / likelihoodScale N <
        I.h * (charge N / (r * u)) * (charge N / (r' * u')) / r)
    (64 * logScale N ^ 12 * (I.h / scH N) * likelihoodScale N) hbad
  refine ⟨D₁, ?_, ?_⟩
  · have hX0 : 0 ≤ 64 * logScale N ^ 12 * (I.h / scH N) * likelihoodScale N := by positivity
    rw [abs_of_nonneg hX0] at hcard
    have h1 : 1 ≤ logScale N ^ 12 * (I.h / scH N) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) hratio
    have hpR : likelihoodScale N ≤ logScale N ^ 12 * (I.h / scH N) * likelihoodScale N :=
      le_mul_of_one_le_left hp0 h1
    have hA : 4096 * (64 * logScale N ^ 12 * (I.h / scH N) * likelihoodScale N) + likelihoodScale N ≤
        (2 ^ 18 + 1) * (logScale N ^ 12 * (likelihoodScale N * (I.h / scH N))) := by
      nlinarith
    have hB := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ |C| * logScale N ^ m)
    have hB' := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 256 * logScale N ^ 4)
    have hYY : 0 ≤ logScale N ^ (m + 16) * (likelihoodScale N * (I.h / scH N)) := by positivity
    have e : 256 * logScale N ^ 4 * (|C| * logScale N ^ m *
        ((2 ^ 18 + 1) * (logScale N ^ 12 * (likelihoodScale N * (I.h / scH N)))))
        = 256 * (2 ^ 18 + 1) * |C| * (logScale N ^ (m + 16) * (likelihoodScale N * (I.h / scH N))) := by
      ring
    have e2 : (1 + 256 * (2 ^ 18 + 1) * |C|) * logScale N ^ (m + 16) * (likelihoodScale N * (I.h / scH N))
        = 256 * (2 ^ 18 + 1) * |C| * (logScale N ^ (m + 16) * (likelihoodScale N * (I.h / scH N)))
          + logScale N ^ (m + 16) * (likelihoodScale N * (I.h / scH N)) := by
      ring
    rw [e2]
    linarith
  · intro i j l hi hj hl hij hil hjl hn hd
    have hi0 : i ∉ D₀ := fun h => hi (Finset.mem_union_left _ h)
    have hj0 : j ∉ D₀ := fun h => hj (Finset.mem_union_left _ h)
    have hl0 : l ∉ D₀ := fun h => hl (Finset.mem_union_left _ h)
    have hi1 : i ∉ D₁ := fun h => hi (Finset.mem_union_right _ h)
    have hj1 : j ∉ D₁ := fun h => hj (Finset.mem_union_right _ h)
    have hl1 : l ∉ D₁ := fun h => hl (Finset.mem_union_right _ h)
    have hpr : I.pr E back (Z i) (Z j) ≤ I.h := le_trans hn hdP
    have hb := hD i j l hi1 hj1 hl1 hij hil hjl (hsp i hi0) (hsp j hj0) (hsp l hl0) hpr hd
    simp only [not_or, not_lt] at hb
    obtain ⟨hb1, hb2⟩ := hb
    have hb2' := (le_div_iff₀ hpos).1 hb2
    unfold Step.pb
    constructor
    · exact hb1
    · have hK : 1 ≤ 1 + 256 * (2 ^ 18 + 1) * |C| := by
        have : (0 : ℝ) ≤ 256 * (2 ^ 18 + 1) * |C| := by positivity
        linarith
      have hS : 0 ≤ I.h * Real.sqrt (N * I.h ^ 3) := by positivity
      exact le_trans hb2' (le_mul_of_one_le_left hS hK)

/-- **Sum over the remaining pairs of triples.** -/
theorem prc_near_sum_triples (C : ℝ) (m : ℕ) (K₀ : ℝ) : ∃ K : ℝ, 0 < K ∧ ∃ k : ℕ, ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → ∀ (T : ℝ) (I : Step N) (E : Env) (back : Bool) (Z : Config N)
      (S : Finset (Fin N)) (Λ₀ : ℝ), I.Scales → I.InTime T → E.β ≤ 1 → PrcTripleAt E I back Z C m →
      0 ≤ Λ₀ → (∀ i ∈ S, ‖(Z i).2‖ ≤ logScale N ^ 2) →
      (∀ i ∈ S, (((S.erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ) ≤ Λ₀) →
      (∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i ≠ j → i ≠ l → j ≠ l → I.near E back (Z i) (Z j) →
        I.pr E back (Z i) (Z l) ≤ I.d →
        I.h * I.pb E back (Z i) (Z j) * I.pb E back (Z i) (Z l) / I.pr E back (Z i) (Z j) * likelihoodScale N
          ≤ K₀ * (I.h * Real.sqrt (N * I.h ^ 3))) →
      ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => I.near E back (Z i) (Z j)),
          ∑ l ∈ ((S.erase i).erase j).filter (fun l => I.pr E back (Z i) (Z l) ≤ I.d),
            I.h * I.pb E back (Z i) (Z j) * I.pb E back (Z i) (Z l) / I.pr E back (Z i) (Z j)
        ≤ K * Λ₀ ^ 2 * logScale N ^ k * (I.h * Real.sqrt (N * I.h ^ 3)) := by
  obtain ⟨N₁, hN₁⟩ := prc_L_sq_sch1_small
  obtain ⟨Np, hNp⟩ := prc_p_large
  refine ⟨10 ^ 9 * |C| * (64 + |K₀|) + 1, by positivity, m + 16, N₁ + Np + 2,
    fun N hN T I E back Z S Λ₀ hI hIT hβ hcov hΛ hsp hdeg hp => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hsmall := hN₁ N (by omega)
  have hp2 := hNp N (by omega)
  have hL1 : 1 ≤ logScale N := prc_logScale_ge_one hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hs : PrcCellScales E I := prc_cell_scales_of hN2 hsmall hβ hI hIT.order
  obtain ⟨hd0, hh0, -, -, -, hdP, hdPd, -⟩ := prc_sc_facts hN2 (h := I.h) (d := I.d) hI
  have hC := prc_tripleAt_abs hL0 hp0 hh0.le hcov
  have hP0 : 0 ≤ I.h * Real.sqrt (N * I.h ^ 3) := by positivity
  have hB0 : 0 ≤ (64 * logScale N ^ 12 + |K₀|) * (I.h * Real.sqrt (N * I.h ^ 3)) := by positivity
  have hX : ∀ r u r' u' : ℝ, PrcAdm E I I.h r u → PrcAdm E I I.d r' u' →
      I.h * (charge N / (r * u)) * (charge N / (r' * u')) / r *
          ((N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4))) ≤
        (64 * logScale N ^ 12 + |K₀|) * (I.h * Real.sqrt (N * I.h ^ 3)) := by
    intro r u r' u' hadm hadm'
    obtain ⟨hr1, -, hru, hu2⟩ := hadm
    obtain ⟨hr1', hr'd, hru', hu2'⟩ := hadm'
    have hr : 0 < r := lt_of_lt_of_le (prc_eps_pos hN2 E) hr1
    have hr' : 0 < r' := lt_of_lt_of_le (prc_eps_pos hN2 E) hr1'
    have hu : 0 < u := lt_of_lt_of_le (div_pos hr hh0) hru
    have hu' : 0 < u' := lt_of_lt_of_le (div_pos hr' hh0) hru'
    have h1 := prc_sum2_bound hN1 hh0.le hr hu hr' hu' hd0.le hr'd hu2 hu2'
    have h2 : (N : ℝ) * I.h ^ 3 * I.d ≤ I.h * Real.sqrt (N * I.h ^ 3) := by
      rw [← prc_nh3_dPlus hN1 hh0]
      exact mul_le_mul_of_nonneg_left hdPd (by positivity)
    have h3 : 64 * logScale N ^ 12 * ((N : ℝ) * I.h ^ 3 * I.d) ≤
        64 * logScale N ^ 12 * (I.h * Real.sqrt (N * I.h ^ 3)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 64 * logScale N ^ 12 * (I.h * Real.sqrt (N * I.h ^ 3)) ≤
        (64 * logScale N ^ 12 + |K₀|) * (I.h * Real.sqrt (N * I.h ^ 3)) := by
      nlinarith [abs_nonneg K₀]
    exact h1.trans (h3.trans h4)
  have hp' : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i ≠ j → i ≠ l → j ≠ l → I.near E back (Z i) (Z j) →
      I.pr E back (Z i) (Z l) ≤ I.d →
      I.h * I.pb E back (Z i) (Z j) * I.pb E back (Z i) (Z l) / I.pr E back (Z i) (Z j) * likelihoodScale N
        ≤ (64 * logScale N ^ 12 + |K₀|) * (I.h * Real.sqrt (N * I.h ^ 3)) := by
    intro i hi j hj l hl hij hil hjl hn hd
    have h1 := hp i hi j hj l hl hij hil hjl hn hd
    have h2 : K₀ * (I.h * Real.sqrt (N * I.h ^ 3)) ≤ |K₀| * (I.h * Real.sqrt (N * I.h ^ 3)) :=
      mul_le_mul_of_nonneg_right (le_abs_self K₀) hP0
    have h3 : |K₀| * (I.h * Real.sqrt (N * I.h ^ 3)) ≤
        (64 * logScale N ^ 12 + |K₀|) * (I.h * Real.sqrt (N * I.h ^ 3)) := by
      nlinarith [abs_nonneg K₀, pow_nonneg hL0 12]
    exact h1.trans (h2.trans h3)
  have H := prc_cell_sum_triples hs (abs_nonneg C) hC hdP I.d hdPd S Λ₀
    ((64 * logScale N ^ 12 + |K₀|) * (I.h * Real.sqrt (N * I.h ^ 3))) hΛ hB0 hsp hdeg hX hp'
  have hL : logScale N ^ (m + 4) ≤ logScale N ^ (m + 16) := pow_le_pow_right₀ hL1 (by omega)
  have hdiff : 0 ≤ 10 ^ 9 * |C| * Λ₀ ^ 2 * (I.h * Real.sqrt (N * I.h ^ 3)) * |K₀| *
      (logScale N ^ (m + 16) - logScale N ^ (m + 4)) := by
    have := sub_nonneg.2 hL
    positivity
  have hextra : 0 ≤ Λ₀ ^ 2 * logScale N ^ (m + 16) * (I.h * Real.sqrt (N * I.h ^ 3)) := by positivity
  have e : 10 ^ 9 * |C| * Λ₀ ^ 2 * logScale N ^ (m + 4) *
      ((64 * logScale N ^ 12 + |K₀|) * (I.h * Real.sqrt (N * I.h ^ 3)))
      = (10 ^ 9 * |C| * (64 + |K₀|)) * Λ₀ ^ 2 * logScale N ^ (m + 16) * (I.h * Real.sqrt (N * I.h ^ 3))
        - 10 ^ 9 * |C| * Λ₀ ^ 2 * (I.h * Real.sqrt (N * I.h ^ 3)) * |K₀| *
          (logScale N ^ (m + 16) - logScale N ^ (m + 4)) := by
    ring
  have e2 : (10 ^ 9 * |C| * (64 + |K₀|) + 1) * Λ₀ ^ 2 * logScale N ^ (m + 16) * (I.h * Real.sqrt (N * I.h ^ 3))
      = (10 ^ 9 * |C| * (64 + |K₀|)) * Λ₀ ^ 2 * logScale N ^ (m + 16) * (I.h * Real.sqrt (N * I.h ^ 3))
        + Λ₀ ^ 2 * logScale N ^ (m + 16) * (I.h * Real.sqrt (N * I.h ^ 3)) := by
    ring
  rw [e2]
  linarith

end ChaosF.Proofs
