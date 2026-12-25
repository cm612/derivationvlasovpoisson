module

public import ChaosF.Section4.Proofs.PrcNearC
public import ChaosF.Section4.Proofs.PrcCovers

/-! # Part F, Section 4: the near prices from the three covering statements (`S:prices`)

`near_prices_of`: the pair covers, the triple covers and the degree statement (at `a+1`) give the
prices `I.Prices` (`StepDefs`) on the complement of a set of size `C L^M p (h/scH)`, with
confidence `a`.  Everything is deterministic on the intersection of the three good sets. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF

theorem near_prices_of (T pad Cf cf a : ℝ) (ha : 0 < a)
    (h1 : PrcPairCover T pad Cf cf (a + 1)) (h2 : PrcTripleCover T pad Cf cf (a + 1))
    (h3 : PrcDegree T pad Cf cf (a + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ I : Step N, I.Scales → I.InTime T → ∀ back : Bool,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G,
        ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * (likelihoodScale N * (I.h / scH N)) ∧
          I.Prices E back (C * logScale N ^ m) Dᶜ Z := by
  obtain ⟨C₁, hC₁, m₁, M₁, H₁⟩ := h1
  obtain ⟨C₂, hC₂, m₂, M₂, H₂⟩ := h2
  obtain ⟨C₃, hC₃, m₃, M₃, H₃⟩ := h3
  obtain ⟨K₁, hK₁, k₁, N₁, L1⟩ := prc_near_pairs_bad C₁ m₁
  obtain ⟨K₃, hK₃, k₃, N₃, L3⟩ := prc_near_triples_bad C₂ m₂
  obtain ⟨K₂, hK₂, k₂, N₂, L2⟩ := prc_near_sum_pairs C₁ m₁
  obtain ⟨K₄, hK₄, k₄, N₄, L4⟩ := prc_near_sum_triples C₂ m₂ K₃
  obtain ⟨Nl, hNl⟩ := prc_lik_large
  -- the exponent and the constants, uniform in everything else
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 * m₃ + k₁ + k₂ + k₃ + k₄ := ⟨_, rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = C₃ + K₁ + K₃ + K₂ * C₃ + K₄ * C₃ ^ 2 + 1 := ⟨_, rfl⟩
  have hK2C3 : 0 < K₂ * C₃ := mul_pos hK₂ hC₃
  have hK4C3 : 0 < K₄ * C₃ ^ 2 := mul_pos hK₄ (pow_pos hC₃ 2)
  have hCf0 : 0 < Cf := by rw [hCf]; linarith
  have hC3Cf : C₃ ≤ Cf := by rw [hCf]; linarith
  have hK1Cf : K₁ ≤ Cf := by rw [hCf]; linarith
  have hK3Cf : K₃ ≤ Cf := by rw [hCf]; linarith
  have hK2Cf : K₂ * C₃ ≤ Cf := by rw [hCf]; linarith
  have hK4Cf : K₄ * C₃ ^ 2 ≤ Cf := by rw [hCf]; linarith
  refine ⟨3 * Cf, by linarith, M, M₁ + M₂ + M₃ + N₁ + N₂ + N₃ + N₄ + Nl + 4, ?_⟩
  intro E hE hTE N hN hN2 I hI hIT back
  have hβ1 : E.β ≤ 1 := by
    have := hE.beta.2
    linarith
  have hN4 : 4 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL1 : 1 ≤ logScale N := prc_logScale_ge_one_deg hN4
  have hL0 : 0 ≤ logScale N := by linarith
  have hp2 : 2 ≤ likelihoodScale N := hNl N (by omega)
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hscH : 0 < scH N := prc_powScale_pos _ hN1
  have hhS : scH N ≤ I.h := by
    apply prc_scH_le_h hN1 I.h
    rcases hI with hIn | hIn | hIn
    · exact Or.inl hIn.1
    · exact Or.inr (Or.inl hIn.1)
    · exact Or.inr (Or.inr hIn.1)
  have hh0 : 0 < I.h := lt_of_lt_of_le hscH hhS
  have hratio : 1 ≤ I.h / scH N := (one_le_div hscH).2 hhS
  -- powers of L and the bookkeeping of the exponents
  have hLpow : ∀ a : ℕ, a ≤ M → logScale N ^ a ≤ logScale N ^ M :=
    fun a ha => prc_near_pow_le hL1 ha
  have hLnn : ∀ a : ℕ, 0 ≤ logScale N ^ a := fun a => pow_nonneg hL0 a
  have key : ∀ (x : ℝ) (a : ℕ), 0 ≤ x → x ≤ Cf → a ≤ M → x * logScale N ^ a ≤ Cf * logScale N ^ M :=
    fun x a hx hxC ha => mul_le_mul hxC (hLpow a ha) (hLnn a) hCf0.le
  -- the three good sets
  obtain ⟨G1, sg1, hG1⟩ := H₁ E hE hTE N (by omega) hN2 I hI hIT back
  obtain ⟨G2, sg2, hG2⟩ := H₂ E hE hTE N (by omega) hN2 I hI hIT back
  obtain ⟨G3, sg3, hG3⟩ := H₃ E hE hTE N (by omega) hN2 I hI hIT back
  refine ⟨G1 ∩ G2 ∩ G3, ?_, ?_⟩
  · refine prc_sg_weaken (prc_sg_inter (prc_sg_inter sg1 sg2 zero_le_one zero_le_one)
      sg3 (by norm_num) zero_le_one) le_rfl ?_
    have := prc_near_three_le_exp hp2
    linarith
  intro Z hZ
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hZ
  obtain ⟨D₀, hD₀card, hD₀speed, hD₀deg⟩ := hG3 Z hz3
  obtain ⟨D₁, hD₁card, hD₁⟩ := L1 N (by omega) T I E back Z D₀ hI hIT hβ1 (hG1 Z hz1) hD₀speed
  obtain ⟨D₃, hD₃card, hD₃⟩ := L3 N (by omega) T I E back Z D₀ hI hIT hβ1 (hG2 Z hz2) hD₀speed
  -- the exceptional set and its complement
  obtain ⟨D, hD⟩ : ∃ D : Finset (Fin N), D = D₀ ∪ D₁ ∪ D₃ := ⟨_, rfl⟩
  have hsub0 : D₀ ⊆ D := by rw [hD]; intro x hx; simp [hx]
  have hsub1 : D₁ ⊆ D := by rw [hD]; intro x hx; simp [hx]
  have hsub3 : D₃ ⊆ D := by rw [hD]; intro x hx; simp [hx]
  have hnot0 : ∀ i, i ∉ D → i ∉ D₀ := fun i hi h0 => hi (hsub0 h0)
  have hnot01 : ∀ i, i ∉ D → i ∉ D₀ ∪ D₁ := fun i hi h => hi (by
    rw [hD]; rcases Finset.mem_union.1 h with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hnot03 : ∀ i, i ∉ D → i ∉ D₀ ∪ D₃ := fun i hi h => hi (by
    rw [hD]; rcases Finset.mem_union.1 h with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ h)
  have hspS : ∀ i ∈ Dᶜ, ‖(Z i).2‖ ≤ logScale N ^ 2 := fun i hi =>
    hD₀speed i (hnot0 i (Finset.mem_compl.1 hi))
  have hdegS : ∀ i ∈ Dᶜ, (((Dᶜ.erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ)
      ≤ C₃ * logScale N ^ m₃ := by
    intro i hi
    exact (prc_near_card_mono (fun a b => I.near E back (Z a) (Z b)) Dᶜ D₀ᶜ
      (prc_near_compl_sub hsub0) i).trans (hD₀deg i (hnot0 i (Finset.mem_compl.1 hi)))
  have hD1' : ∀ i j : Fin N, i ∈ Dᶜ → j ∈ Dᶜ → i ≠ j → I.near E back (Z i) (Z j) →
      I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) ≤ I.h / likelihoodScale N ∧
      I.pb E back (Z i) (Z j) / I.pu E back (Z i) (Z j) ≤ powScale (-9000) N := fun i j hi hj hij hn =>
    hD₁ i j (hnot01 i (Finset.mem_compl.1 hi)) (hnot01 j (Finset.mem_compl.1 hj)) hij hn
  have hmax1S : ∀ i ∈ Dᶜ, ∀ j ∈ Dᶜ, i ≠ j → I.near E back (Z i) (Z j) →
      I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) ≤ I.h / likelihoodScale N :=
    fun i hi j hj hij hn => (hD1' i j hi hj hij hn).1
  have hW3 : ∀ i ∈ Dᶜ, ∀ j ∈ Dᶜ, ∀ l ∈ Dᶜ, i ≠ j → i ≠ l → j ≠ l → I.near E back (Z i) (Z j) →
      I.pr E back (Z i) (Z l) ≤ I.d →
      I.h * I.pb E back (Z i) (Z l) / I.pr E back (Z i) (Z j) ≤ powScale (-9000) N ∧
      I.h * I.pb E back (Z i) (Z j) * I.pb E back (Z i) (Z l) / I.pr E back (Z i) (Z j) * likelihoodScale N
        ≤ K₃ * (I.h * Real.sqrt (N * I.h ^ 3)) := fun i hi j hj l hl hij hil hjl hn hd =>
    hD₃ i j l (hnot03 i (Finset.mem_compl.1 hi)) (hnot03 j (Finset.mem_compl.1 hj))
      (hnot03 l (Finset.mem_compl.1 hl)) hij hil hjl hn hd
  -- the sums over the remaining pairs and triples
  have hS1 := L2 N (by omega) T I E back Z Dᶜ (C₃ * logScale N ^ m₃) hI hIT hβ1 (hG1 Z hz1) (mul_nonneg hC₃.le (hLnn _))
    hspS (fun i hi => hdegS i hi) (fun i hi j hj hij hn => hmax1S i hi j hj hij hn)
  have hS2 := L4 N (by omega) T I E back Z Dᶜ (C₃ * logScale N ^ m₃) hI hIT hβ1 (hG2 Z hz2)
    (mul_nonneg hC₃.le (hLnn _)) hspS (fun i hi => hdegS i hi)
    (fun i hi j hj l hl hij hil hjl hn hd => (hW3 i hi j hj l hl hij hil hjl hn hd).2)
  -- the constants absorbed into `3 Cf L^M`
  have s1 : K₂ * (C₃ * logScale N ^ m₃) * logScale N ^ k₂ ≤ 3 * Cf * logScale N ^ M := by
    have hX : logScale N ^ m₃ * logScale N ^ k₂ ≤ logScale N ^ M := by
      rw [← pow_add]; exact hLpow _ (by omega)
    have e : K₂ * (C₃ * logScale N ^ m₃) * logScale N ^ k₂
        = (K₂ * C₃) * (logScale N ^ m₃ * logScale N ^ k₂) := by ring
    rw [e]
    have := mul_le_mul hK2Cf hX (mul_nonneg (hLnn _) (hLnn _)) hCf0.le
    nlinarith [mul_nonneg hCf0.le (hLnn M)]
  have s2 : K₄ * (C₃ * logScale N ^ m₃) ^ 2 * logScale N ^ k₄ ≤ 3 * Cf * logScale N ^ M := by
    have hX : (logScale N ^ m₃) ^ 2 * logScale N ^ k₄ ≤ logScale N ^ M := by
      rw [← pow_mul, ← pow_add]; exact hLpow _ (by omega)
    have e : K₄ * (C₃ * logScale N ^ m₃) ^ 2 * logScale N ^ k₄
        = (K₄ * C₃ ^ 2) * ((logScale N ^ m₃) ^ 2 * logScale N ^ k₄) := by ring
    rw [e]
    have := mul_le_mul hK4Cf hX (mul_nonneg (pow_nonneg (hLnn _) 2) (hLnn _)) hCf0.le
    nlinarith [mul_nonneg hCf0.le (hLnn M)]
  -- the cardinality of the exceptional set
  have hcardD : ((D.card : ℕ) : ℝ) ≤ (D₀.card : ℝ) + D₁.card + D₃.card := by
    have h4 : D.card ≤ D₀.card + D₁.card + D₃.card := by
      rw [hD]
      have := Finset.card_union_le (D₀ ∪ D₁) D₃
      have := Finset.card_union_le D₀ D₁
      omega
    exact_mod_cast h4
  have hpfac : likelihoodScale N ≤ likelihoodScale N * (I.h / scH N) :=
    le_mul_of_one_le_right hp0 hratio
  have hsumcard : (D.card : ℝ) ≤ 3 * (Cf * logScale N ^ M * (likelihoodScale N * (I.h / scH N))) := by
    have hpr0 : 0 ≤ likelihoodScale N * (I.h / scH N) := mul_nonneg hp0 (by linarith [hratio])
    have hA := mul_le_mul_of_nonneg_right (key C₃ m₃ hC₃.le hC3Cf (by omega)) hpr0
    have hB := mul_le_mul_of_nonneg_right (key K₁ k₁ hK₁.le hK1Cf (by omega)) hpr0
    have hC := mul_le_mul_of_nonneg_right (key K₃ k₃ hK₃.le hK3Cf (by omega)) hpr0
    have hD0 : (D₀.card : ℝ) ≤ C₃ * logScale N ^ m₃ * (likelihoodScale N * (I.h / scH N)) :=
      hD₀card.trans (mul_le_mul_of_nonneg_left hpfac (mul_nonneg hC₃.le (hLnn _)))
    have hD1 : (D₁.card : ℝ) ≤ K₁ * logScale N ^ k₁ * (likelihoodScale N * (I.h / scH N)) :=
      hD₁card.trans (mul_le_mul_of_nonneg_left hpfac (mul_nonneg hK₁.le (hLnn _)))
    have hD3 : (D₃.card : ℝ) ≤ K₃ * logScale N ^ k₃ * (likelihoodScale N * (I.h / scH N)) := hD₃card
    linarith
  refine ⟨D, ?_, ?_⟩
  · have hC : 0 ≤ 3 * Cf * logScale N ^ M := by positivity
    calc (D.card : ℝ) ≤ 3 * (Cf * logScale N ^ M * (likelihoodScale N * (I.h / scH N))) := hsumcard
      _ = 3 * Cf * logScale N ^ M * (likelihoodScale N * (I.h / scH N)) := by ring
  · refine { speed := ?_, degree := ?_, sum₁ := ?_, sum₂ := ?_, max₁ := ?_, max₂ := ?_, max₃ := ?_ }
    · exact hspS
    · intro i hi
      have hb := hdegS i hi
      have hc : C₃ * logScale N ^ m₃ ≤ 3 * Cf * logScale N ^ M := by
        have := key C₃ m₃ hC₃.le hC3Cf (by omega)
        nlinarith [mul_nonneg hCf0.le (hLnn M)]
      linarith
    · have := hS1
      have hh : 0 ≤ I.h := hh0.le
      calc _ ≤ K₂ * (C₃ * logScale N ^ m₃) * logScale N ^ k₂ * I.h := hS1
        _ ≤ 3 * Cf * logScale N ^ M * I.h := mul_le_mul_of_nonneg_right s1 hh
    · have hh : 0 ≤ I.h * Real.sqrt (N * I.h ^ 3) := by positivity
      calc _ ≤ K₄ * (C₃ * logScale N ^ m₃) ^ 2 * logScale N ^ k₄ * (I.h * Real.sqrt (N * I.h ^ 3)) := hS2
        _ ≤ 3 * Cf * logScale N ^ M * (I.h * Real.sqrt (N * I.h ^ 3)) := mul_le_mul_of_nonneg_right s2 hh
    · intro i hi j hj hij hn
      exact (hD1' i j hi hj hij hn).1
    · intro i hi j hj hij hn
      exact (hD1' i j hi hj hij hn).2
    · intro i hi j hj k hk hij hik hjk hn hd
      exact (hW3 i hi j hj k hk hij hik hjk hn hd).1

end ChaosF.Proofs
