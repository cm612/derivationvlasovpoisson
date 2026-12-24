module

public import ChaosF.Section3.Proofs.ForestOneLevel
public import ChaosF.Section2.LikelihoodDefs

/-! # The forest estimate at all levels (`fo_one`) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal
open ChaosF S3 VisitTest

namespace ChaosF.Proofs

/-- The finite set of possible levels `g`: the constants and the dyadic levels. -/
noncomputable def fo1Gset (N : ℕ) : Finset ℝ :=
  {0, cStar, lStar, aStar, EStar} ∪
    (Finset.range (Nat.log 2 N + 1)).image (fun l : ℕ => (l : ℝ) * Real.log 2 / (eP * Real.log N))

lemma fo1_eP : 0 < eP := by unfold eP eta; norm_num

lemma fo1_eP1 : eP ≤ 1 := by unfold eP eta; norm_num

lemma fo1_EE : EStar * eP ≤ 1 := by unfold EStar eP eta; norm_num

lemma fo1_gset_mem (N : ℕ) (hN : 2 ≤ N) (g : ℝ) (hg : IsLevel N g) (hc : cStar ≤ g) :
    g ∈ fo1Gset N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  obtain ⟨hgI, hcase⟩ := hg
  rcases hcase with h | ⟨l, hl⟩
  · unfold fo1Gset
    apply Finset.mem_union_left
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
  · unfold sc at hl
    have hx : g * eP ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hgI.2 fo1_eP.le) fo1_EE
    have hpow : (2 : ℝ) ^ l ≤ N := by
      rw [← hl]
      calc (N : ℝ) ^ (g * eP) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hx
        _ = N := Real.rpow_one _
    have hnat : 2 ^ l ≤ N := by exact_mod_cast hpow
    have hlN : l ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hnat
    have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hlog : (g * eP) * Real.log N = (l : ℝ) * Real.log 2 := by
      have := congrArg Real.log hl
      rw [Real.log_rpow hN0, Real.log_pow] at this
      exact this
    have hgeq : g = (l : ℝ) * Real.log 2 / (eP * Real.log N) := by
      rw [eq_div_iff (mul_pos fo1_eP hlogN).ne', ← hlog]
      ring
    unfold fo1Gset
    apply Finset.mem_union_right
    exact Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), hgeq.symm⟩

lemma fo1_lset_mem (N m : ℕ) (hN : 2 ≤ N) (g : ℝ) (hg : g ∈ Icc cStar EStar) (l : ℕ)
    (hU : (2 : ℝ) ^ l * (sc (-(v2 g) * eP) N / 2) ≤ (N : ℝ) ^ m) :
    l ∈ Finset.range (Nat.log 2 (N ^ (m + 2)) + 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hv2 : 0 ≤ v2 g ∧ v2 g ≤ 1 := by
    obtain ⟨h1, h2⟩ := hg
    have hd : 0 < EStar - cStar := by unfold EStar cStar; norm_num
    have hf0 : 0 ≤ (g - cStar) / (EStar - cStar) := div_nonneg (by linarith) hd.le
    have hf1 : (g - cStar) / (EStar - cStar) ≤ 1 := by rw [div_le_one hd]; linarith
    unfold v2 affineLevel
    have p1 := mul_nonneg hf0 (by norm_num : (0 : ℝ) ≤ 7188 / 10000 - 30 / 10000)
    have p2 := mul_le_mul_of_nonneg_right hf1 (by norm_num : (0 : ℝ) ≤ 7188 / 10000 - 30 / 10000)
    constructor <;> linarith
  have hx : -1 ≤ -(v2 g) * eP := by
    have : v2 g * eP ≤ 1 := le_trans (mul_le_mul_of_nonneg_left fo1_eP1 hv2.1) (by linarith [hv2.2])
    linarith
  have hs : (N : ℝ)⁻¹ ≤ sc (-(v2 g) * eP) N := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1 hx
    rw [Real.rpow_neg_one] at h
    unfold sc; exact h
  have h1 : (2 : ℝ) ^ l * ((N : ℝ)⁻¹ / 2) ≤ (2 : ℝ) ^ l * (sc (-(v2 g) * eP) N / 2) :=
    mul_le_mul_of_nonneg_left (by linarith [hs]) (by positivity)
  have hkey : (2 : ℝ) ^ l * ((N : ℝ)⁻¹ / 2) ≤ (N : ℝ) ^ m := h1.trans hU
  have h3 : (2 : ℝ) ^ l ≤ (N : ℝ) ^ m * (2 * N) := by
    have e : (2 : ℝ) ^ l = (2 : ℝ) ^ l * ((N : ℝ)⁻¹ / 2) * (2 * N) := by
      field_simp
    rw [e]; exact mul_le_mul_of_nonneg_right hkey (by positivity)
  have h4 : (N : ℝ) ^ m * (2 * N) ≤ (N : ℝ) ^ (m + 2) := by
    rw [pow_add]
    have : (2 : ℝ) * N ≤ (N : ℝ) ^ 2 := by nlinarith
    nlinarith [pow_nonneg hN0.le m]
  have hnat : 2 ^ l ≤ N ^ (m + 2) := by exact_mod_cast (h3.trans h4)
  exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hnat))

lemma fo1_log2_le (M : ℕ) (hM : 1 ≤ M) : (Nat.log 2 M : ℝ) ≤ 2 * Real.log M := by
  have h2 : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 (by omega)
  have h3 : (2 : ℝ) ^ Nat.log 2 M ≤ M := by exact_mod_cast h2
  have hlog := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at hlog
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hk : (0 : ℝ) ≤ Nat.log 2 M := Nat.cast_nonneg _
  have hLM : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  nlinarith [mul_le_mul_of_nonneg_left hl2.le hk]

lemma fo1_card (N m : ℕ) (hN : 2 ≤ N) :
    (((fo1Gset N) ×ˢ (Finset.range (Nat.log 2 (N ^ (m + 2)) + 1))).card : ℝ) ≤
      (20 * ((m : ℝ) + 2) + 8) * Real.exp (logScale N) := by
  have hGcard : (fo1Gset N).card ≤ Nat.log 2 N + 6 := by
    unfold fo1Gset
    have u := Finset.card_union_le ({0, cStar, lStar, aStar, EStar} : Finset ℝ)
      ((Finset.range (Nat.log 2 N + 1)).image
        (fun l : ℕ => (l : ℝ) * Real.log 2 / (eP * Real.log N)))
    have c1 := Finset.card_insert_le (0 : ℝ) ({cStar, lStar, aStar, EStar} : Finset ℝ)
    have c2 := Finset.card_insert_le cStar ({lStar, aStar, EStar} : Finset ℝ)
    have c3 := Finset.card_insert_le lStar ({aStar, EStar} : Finset ℝ)
    have c4 := Finset.card_insert_le aStar ({EStar} : Finset ℝ)
    have c5 := Finset.card_singleton EStar
    have c6 : ((Finset.range (Nat.log 2 N + 1)).image
        (fun l : ℕ => (l : ℝ) * Real.log 2 / (eP * Real.log N))).card ≤ Nat.log 2 N + 1 := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_range]
    omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hPc : ((fo1Gset N) ×ˢ (Finset.range (Nat.log 2 (N ^ (m + 2)) + 1))).card =
      (fo1Gset N).card * (Nat.log 2 (N ^ (m + 2)) + 1) := by
    rw [Finset.card_product, Finset.card_range]
  rw [hPc, Nat.cast_mul]
  have hA : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := fo1_log2_le N (by omega)
  have hB : (Nat.log 2 (N ^ (m + 2)) : ℝ) ≤ 2 * ((m : ℝ) + 2) * Real.log N := by
    have := fo1_log2_le (N ^ (m + 2)) (Nat.one_le_pow _ _ (by omega))
    rw [Nat.cast_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hGr : ((fo1Gset N).card : ℝ) ≤ 2 * Real.log N + 6 := by
    have : ((fo1Gset N).card : ℝ) ≤ ((Nat.log 2 N : ℕ) : ℝ) + 6 := by exact_mod_cast hGcard
    linarith
  have hLr : ((Nat.log 2 (N ^ (m + 2)) + 1 : ℕ) : ℝ) ≤ 2 * ((m : ℝ) + 2) * Real.log N + 1 := by
    push_cast; linarith
  have ht0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hcard : ((fo1Gset N).card : ℝ) * ((Nat.log 2 (N ^ (m + 2)) + 1 : ℕ) : ℝ) ≤
      (2 * Real.log N + 6) * (2 * ((m : ℝ) + 2) * Real.log N + 1) := by
    apply mul_le_mul hGr hLr (Nat.cast_nonneg _) (by positivity)
  set t := Real.log N with ht
  have hexp2 : t ^ 2 / 2 ≤ Real.exp t := by
    have := Real.pow_div_factorial_le_exp (x := t) ht0 2
    norm_num [Nat.factorial] at this
    exact this
  have hexp1 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
  have hexp0 : 1 ≤ Real.exp t := Real.one_le_exp ht0
  have hmono : Real.exp t ≤ Real.exp (logScale N) := by
    apply Real.exp_le_exp.2
    rw [fo_logScale]
    exact Real.log_le_log hN0 (by linarith)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpoly : (2 * t + 6) * (2 * ((m : ℝ) + 2) * t + 1) ≤
      (20 * ((m : ℝ) + 2) + 8) * Real.exp t := by
    nlinarith [mul_nonneg hm0 ht0, mul_nonneg (mul_nonneg hm0 ht0) ht0, mul_nonneg ht0 hm0]
  have hfin : (2 * Real.log N + 6) * (2 * ((m : ℝ) + 2) * Real.log N + 1) ≤
      (20 * ((m : ℝ) + 2) + 8) * Real.exp (logScale N) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  exact (hcard.trans hfin)

/-- The conclusion of `fo_level` for one level `g` and one speed `U₂`, as a property of `Z`. -/
def FoZProp (φ : ℝ → ℝ → Phase → Phase) (t₀ β k : ℝ) (N : ℕ) (K g U₂ : ℝ) (m m₀ : ℕ)
    (C Λ₀ : ℝ) (Z : Config N) : Prop :=
  ∀ Lst : Finset VisitTest, (∀ τ ∈ Lst, ForestTube N g K U₂ m τ) →
    (Lst.card : ℝ) ≤ forestListSize β N k g U₂ (Λ₀ * logScale N ^ m) →
    ∀ Vs : Finset Pos, (Vs.card : ℝ) ≤ 2 * k → (∀ v ∈ Vs, ‖v‖ ≤ (N : ℝ) ^ m) →
    ∀ 𝒯 : Finset (Finset (Fin N)), (∀ X ∈ 𝒯, ∀ Y ∈ 𝒯, X ≠ Y → Disjoint X Y) →
    (∀ X ∈ 𝒯, IsTreeSet φ t₀ Z m₀ X ∧ ∃ v ∈ Vs, Qualifies φ t₀ Z g K Lst X v) →
    (𝒯.card : ℝ) ≤ C * k * sc (max (2 * cStar - g) 0 * eP) N

theorem fo_one (T pad Cf cf : ℝ) (m m₀ : ℕ) (a K C₁ Λ₀ : ℝ) (ha : 0 < a) (hK : 0 < K)
    (hC₁ : 1 ≤ C₁) (hΛ : 0 < Λ₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ,
      ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ k : ℝ,
      likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N →
      ∃ G : Set (Config N), SampleGood (a + 1) 1 (RepulsiveChaos.productLaw f t₀ N) G ∧
        ∀ Z ∈ G, ForestOK₁ φ t₀ β k Z m m₀ K (Λ₀ * logScale N ^ m) C := by
  obtain ⟨C, hC1, N₀L, hL⟩ := fo_level T pad Cf cf m m m₀ (a + 3) K C₁ Λ₀ (by linarith) hK hC₁ hΛ
  obtain ⟨N₁, hN₁⟩ := fo_rpow_ge (20 * ((m : ℝ) + 2) + 8) (100315 * eta)
    (by unfold eta; norm_num)
  refine ⟨C, by linarith, N₀L + N₁ + 2, fun β hβ f hf φ hφ N hN hN2 t₀ ht k hk1 hk2 => ?_⟩
  have hNa : N₀L ≤ N := by omega
  have hNb : N₁ ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hLk : 20 * ((m : ℝ) + 2) + 8 ≤ likelihoodScale N := by
    have := hN₁ N hNb; unfold likelihoodScale; exact this
  have hLk1 : 1 ≤ likelihoodScale N := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hL1 : 1 ≤ logScale N := by
    rw [fo_logScale, show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  -- the good event of one pair (level, speed)
  have hQ : ∀ p : ℝ × ℕ, ∃ G : Set (Config N),
      (p.1 ∈ Icc cStar EStar ∧ (2 : ℝ) ^ p.2 * (sc (-(v2 p.1) * eP) N / 2) ≤ (N : ℝ) ^ m) →
      (MeasurableSet G ∧
        Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t₀) Gᶜ ≤
          ENNReal.ofReal (Real.exp (-((a + 3) * k * logScale N))) ∧
        ∀ Z ∈ G, FoZProp φ t₀ β k N K p.1 ((2 : ℝ) ^ p.2 * (sc (-(v2 p.1) * eP) N / 2)) m m₀ C Λ₀ Z) := by
    intro p
    by_cases hp : p.1 ∈ Icc cStar EStar ∧ (2 : ℝ) ^ p.2 * (sc (-(v2 p.1) * eP) N / 2) ≤ (N : ℝ) ^ m
    · have hsc : 0 ≤ sc (-(v2 p.1) * eP) N := by unfold sc; exact Real.rpow_nonneg hN0.le _
      have h1 : (1 : ℝ) ≤ 2 ^ p.2 := one_le_pow₀ (by norm_num)
      have hU : sc (-(v2 p.1) * eP) N / 2 ≤ (2 : ℝ) ^ p.2 * (sc (-(v2 p.1) * eP) N / 2) := by
        nlinarith
      obtain ⟨G, h1', h2', h3'⟩ := hL β hβ f hf φ hφ N hNa hN2 t₀ ht k hk1 hk2 p.1 hp.1
        ((2 : ℝ) ^ p.2 * (sc (-(v2 p.1) * eP) N / 2)) hU hp.2
      exact ⟨G, fun _ => ⟨h1', h2', h3'⟩⟩
    · exact ⟨∅, fun h => absurd h hp⟩
  choose Gf hGf using hQ
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℝ × ℕ), P =
      (fo1Gset N ×ˢ Finset.range (Nat.log 2 (N ^ (m + 2)) + 1)).filter (fun p : ℝ × ℕ =>
        p.1 ∈ Icc cStar EStar ∧ (2 : ℝ) ^ p.2 * (sc (-(v2 p.1) * eP) N / 2) ≤ (N : ℝ) ^ m) :=
    ⟨_, rfl⟩
  have hPmem : ∀ p ∈ P, p.1 ∈ Icc cStar EStar ∧
      (2 : ℝ) ^ p.2 * (sc (-(v2 p.1) * eP) N / 2) ≤ (N : ℝ) ^ m := by
    intro p hp; rw [hP] at hp; exact (Finset.mem_filter.1 hp).2
  obtain ⟨G, hGmeas, hGbd, hGmem⟩ := fl_union
    (Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t₀)) P Gf
    (Real.exp (-((a + 3) * k * logScale N))) (Real.exp_pos _).le
    (fun p hp => ⟨(hGf p (hPmem p hp)).1, (hGf p (hPmem p hp)).2.1⟩)
  have hcardP : (P.card : ℝ) ≤ (20 * ((m : ℝ) + 2) + 8) * Real.exp (logScale N) := by
    have h1 : P.card ≤ ((fo1Gset N) ×ˢ Finset.range (Nat.log 2 (N ^ (m + 2)) + 1)).card := by
      rw [hP]; exact Finset.card_filter_le _ _
    have h2 : (P.card : ℝ) ≤ (((fo1Gset N) ×ˢ Finset.range (Nat.log 2 (N ^ (m + 2)) + 1)).card : ℝ) := by
      exact_mod_cast h1
    exact h2.trans (fo1_card N m hN2)
  have hCPexp : 20 * ((m : ℝ) + 2) + 8 ≤ Real.exp (likelihoodScale N) := by
    have := Real.add_one_le_exp (likelihoodScale N)
    linarith
  have hexp : (P.card : ℝ) * Real.exp (-((a + 3) * k * logScale N)) ≤
      Real.exp (-(a + 1) * likelihoodScale N) := by
    have hkL : likelihoodScale N ≤ k := hk1
    calc (P.card : ℝ) * Real.exp (-((a + 3) * k * logScale N))
        ≤ ((20 * ((m : ℝ) + 2) + 8) * Real.exp (logScale N)) *
            Real.exp (-((a + 3) * k * logScale N)) :=
          mul_le_mul_of_nonneg_right hcardP (Real.exp_pos _).le
      _ ≤ (Real.exp (likelihoodScale N) * Real.exp (logScale N)) *
            Real.exp (-((a + 3) * k * logScale N)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCPexp (Real.exp_pos _).le)
            (Real.exp_pos _).le
      _ = Real.exp (likelihoodScale N + logScale N + -((a + 3) * k * logScale N)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(a + 1) * likelihoodScale N) := by
          apply Real.exp_le_exp.2
          have hk' : 0 ≤ (k - likelihoodScale N) * ((a + 3) * logScale N) :=
            mul_nonneg (by linarith) (by positivity)
          have hX : 0 ≤ (likelihoodScale N - 1) * ((a + 3) * logScale N - (a + 2)) :=
            mul_nonneg (by linarith) (by nlinarith)
          nlinarith
  refine ⟨G, ⟨hGmeas, ?_⟩, ?_⟩
  · rw [one_mul]
    exact hGbd.trans (ENNReal.ofReal_le_ofReal hexp)
  · intro Z hZ
    unfold ForestOK₁
    intro g hg hcg l U₂ hU
    have hmem : (g, l) ∈ P := by
      rw [hP]
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨fo1_gset_mem N hN2 g hg hcg, fo1_lset_mem N m hN2 g ⟨hcg, hg.1.2⟩ l hU⟩,
        ⟨⟨hcg, hg.1.2⟩, hU⟩⟩
    have hZG := hGmem Z hZ (g, l) hmem
    exact (hGf (g, l) ⟨⟨hcg, hg.1.2⟩, hU⟩).2.2 Z hZG

end ChaosF.Proofs
