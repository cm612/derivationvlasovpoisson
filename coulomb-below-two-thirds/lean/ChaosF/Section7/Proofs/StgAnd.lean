module

public import ChaosF.Section7.Proofs.TasmScale

/-! # The conjunction of two statements on one array.

`OnArray` statements at the level `a + 1` combine to one at the level `a`, provided both are monotone: increasing `Λ₁`
and decreasing `c` keep them true. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical

/-- Monotonicity of a statement on one array in the thresholds `Λ₁` (upwards) and `c` (downwards). -/
def stg_Mono (Q : ∀ {N : ℕ}, Pred → Restart N → Bool → Config N → (Λ Λ₁ c : ℝ) → (S₀ S : Finset (Fin N)) → Prop) :
    Prop :=
  ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool) (Z : Config N) (Λ Λ₁ Λ₁' c c' : ℝ) (S₀ S : Finset (Fin N)),
    3 ≤ N → (∃ Λl, L.Ok F Λl) → Λ₁ ≤ Λ₁' → c' ≤ c → Q F L back Z Λ Λ₁ c S₀ S → Q F L back Z Λ Λ₁' c' S₀ S

theorem stg_mono_and (Q₁ Q₂ : ∀ {N : ℕ}, Pred → Restart N → Bool → Config N → (Λ Λ₁ c : ℝ) → (S₀ S : Finset (Fin N)) → Prop)
    (h1 : stg_Mono Q₁) (h2 : stg_Mono Q₂) :
    stg_Mono fun F L back Z Λ Λ₁ c S₀ S => Q₁ F L back Z Λ Λ₁ c S₀ S ∧ Q₂ F L back Z Λ Λ₁ c S₀ S :=
  fun F N L back Z Λ Λ₁ Λ₁' c c' S₀ S h3 hL hΛ hc h =>
    ⟨h1 F N L back Z Λ Λ₁ Λ₁' c c' S₀ S h3 hL hΛ hc h.1, h2 F N L back Z Λ Λ₁ Λ₁' c c' S₀ S h3 hL hΛ hc h.2⟩

/-- The conjunction of two `OnArray` statements. -/
theorem stg_onArray_and (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ)
    (Q₁ Q₂ : ∀ {N : ℕ}, Pred → Restart N → Bool → Config N → (Λ Λ₁ c : ℝ) → (S₀ S : Finset (Fin N)) → Prop)
    (m1 : stg_Mono Q₁) (m2 : stg_Mono Q₂) (h1 : OnArray P Bs T pad Cf cf (a + 1) Q₁)
    (h2 : OnArray P Bs T pad Cf cf (a + 1) Q₂) :
    OnArray P Bs T pad Cf cf a fun F L back Z Λ Λ₁ c S₀ S =>
      Q₁ F L back Z Λ Λ₁ c S₀ S ∧ Q₂ F L back Z Λ Λ₁ c S₀ S := by
  intro Cl ml Ct mt
  obtain ⟨C₁, c₁, hC₁, hc₁, n₁, N₁, g1⟩ := h1 Cl ml Ct mt
  obtain ⟨C₂, c₂, hC₂, hc₂, n₂, N₂, g2⟩ := h2 Cl ml Ct mt
  refine ⟨C₁ + C₂, min c₁ c₂, by positivity, lt_min hc₁ hc₂, max n₁ n₂, max N₁ (max N₂ 3),
    fun F N L back hN hS hL => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := ((le_max_left N₂ 3).trans (le_max_right _ _)).trans hN
  have h3 : 3 ≤ N := ((le_max_right N₂ 3).trans (le_max_right _ _)).trans hN
  have hp1 : 1 ≤ likelihoodScale N := (tut_log_le_p N (by omega)).2
  have hL1 := (tasm_logScale N h3).1
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  obtain ⟨G₁, hG₁, k1⟩ := g1 F N L back hN1 hS hL
  obtain ⟨G₂, hG₂, k2⟩ := g2 F N L back hN2 hS hL
  refine ⟨G₁ ∩ G₂, tasm_sampleGood_inter a hp1 _ _ _ hG₁ hG₂, fun Z hZ S₀ hpr hB => ?_⟩
  obtain ⟨O₁, hO₁, q1⟩ := k1 Z hZ.1 S₀ hpr hB
  obtain ⟨O₂, hO₂, q2⟩ := k2 Z hZ.2 S₀ hpr hB
  have e1 : logScale N ^ n₁ ≤ logScale N ^ max n₁ n₂ := pow_le_pow_right₀ hL1 (le_max_left _ _)
  have e2 : logScale N ^ n₂ ≤ logScale N ^ max n₁ n₂ := pow_le_pow_right₀ hL1 (le_max_right _ _)
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans hp1
  have hsum : (C₁ + C₂) * logScale N ^ max n₁ n₂ =
      C₁ * logScale N ^ max n₁ n₂ + C₂ * logScale N ^ max n₁ n₂ := by ring
  have f1 : C₁ * logScale N ^ n₁ ≤ (C₁ + C₂) * logScale N ^ max n₁ n₂ := by
    have h4 := mul_le_mul_of_nonneg_left e1 hC₁.le
    have h5 := mul_nonneg hC₂.le (pow_nonneg hL0 (max n₁ n₂))
    linarith
  have f2 : C₂ * logScale N ^ n₂ ≤ (C₁ + C₂) * logScale N ^ max n₁ n₂ := by
    have h4 := mul_le_mul_of_nonneg_left e2 hC₂.le
    have h5 := mul_nonneg hC₁.le (pow_nonneg hL0 (max n₁ n₂))
    linarith
  refine ⟨O₁ ∪ O₂, ?_, fun S hS' => ⟨?_, ?_⟩⟩
  · have hu : ((O₁ ∪ O₂).card : ℝ) ≤ (O₁.card : ℝ) + O₂.card := by exact_mod_cast Finset.card_union_le O₁ O₂
    have g1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hC₁.le) hp0
    have g2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 hC₂.le) hp0
    rw [hsum, add_mul]
    linarith
  · refine m1 F N L back Z _ _ _ _ _ S₀ S h3 ⟨_, hL⟩ f1 (min_le_left _ _) (q1 S fun i hi => ?_)
    have := Finset.mem_sdiff.1 (hS' hi)
    exact Finset.mem_sdiff.2 ⟨this.1, fun h => this.2 (Finset.mem_union_left _ h)⟩
  · refine m2 F N L back Z _ _ _ _ _ S₀ S h3 ⟨_, hL⟩ f2 (min_le_right _ _) (q2 S fun i hi => ?_)
    have := Finset.mem_sdiff.1 (hS' hi)
    exact Finset.mem_sdiff.2 ⟨this.1, fun h => this.2 (Finset.mem_union_right _ h)⟩

end ChaosF.Proofs
