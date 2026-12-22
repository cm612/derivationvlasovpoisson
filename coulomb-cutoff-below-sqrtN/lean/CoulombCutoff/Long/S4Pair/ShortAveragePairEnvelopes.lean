module

public import CoulombCutoff.Long.S4Pair.ShortAverageWindowEnvelope

/-! Choosing a contributing time for each retained pair does not require
any joint measurability of the choices or of the original pair costs. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- Choose an envelope from any contributing time. If there is no such
time, the zero envelope works on the entire block. -/
theorem shortAvg_pair_envelope_or_zero {a b : ℝ} {B : ℝ≥0∞} (cost : ℝ → ℝ≥0∞)
    (h : ∀ t₀ ∈ Icc a b, cost t₀ ≠ 0 →
      ∃ major : ℝ → ℝ≥0∞, Measurable major ∧
        (∀ t ∈ Icc a b, cost t ≤ major t) ∧ (∫⁻ t in Icc a b, major t) ≤ B) :
    ∃ major : ℝ → ℝ≥0∞, Measurable major ∧
      (∀ t ∈ Icc a b, cost t ≤ major t) ∧ (∫⁻ t in Icc a b, major t) ≤ B := by
  by_cases hhit : ∃ t₀ ∈ Icc a b, cost t₀ ≠ 0
  · obtain ⟨t₀, ht₀, hz⟩ := hhit
    exact h t₀ ht₀ hz
  · refine ⟨fun _ => 0, measurable_const, ?_, ?_⟩
    · intro t ht
      have hz : cost t = 0 := not_not.1 (fun hn => hhit ⟨t, ht, hn⟩)
      exact hz.le
    · simp

/-- The fixed block, shell and ordered-pair labels need no measurable
structure: the downstream integral uses only time measurability for
each envelope. -/
theorem shortAvg_choose_pair_envelopes {ι κ jdx : Type*} [DecidableEq ι]
    (blocks : Finset jdx) (shells : Finset κ) (H : jdx → Finset ι)
    (a b : jdx → ℝ) (cost : jdx → κ → ι × ι → ℝ → ℝ≥0∞)
    (B : jdx → κ → ℝ≥0∞)
    (h : ∀ j ∈ blocks, ∀ k ∈ shells, ∀ p ∈ H j ×ˢ H j,
      ∀ t₀ ∈ Icc (a j) (b j), cost j k p t₀ ≠ 0 →
      ∃ major : ℝ → ℝ≥0∞, Measurable major ∧
        (∀ t ∈ Icc (a j) (b j), cost j k p t ≤ major t) ∧
        (∫⁻ t in Icc (a j) (b j), major t) ≤ B j k) :
    ∃ major : jdx → κ → ι × ι → ℝ → ℝ≥0∞, ∀ j ∈ blocks, ∀ k ∈ shells,
      ∀ p ∈ H j ×ˢ H j, Measurable (major j k p) ∧
        (∀ t ∈ Icc (a j) (b j), cost j k p t ≤ major j k p t) ∧
        (∫⁻ t in Icc (a j) (b j), major j k p t) ≤ B j k := by
  classical
  have h' (j : jdx) (k : κ) (p : ι × ι) :
      ∃ M : ℝ → ℝ≥0∞, j ∈ blocks → k ∈ shells → p ∈ H j ×ˢ H j →
        Measurable M ∧ (∀ t ∈ Icc (a j) (b j), cost j k p t ≤ M t) ∧
        (∫⁻ t in Icc (a j) (b j), M t) ≤ B j k := by
    by_cases hmem : j ∈ blocks ∧ k ∈ shells ∧ p ∈ H j ×ˢ H j
    · obtain ⟨M, hM⟩ := shortAvg_pair_envelope_or_zero (cost j k p)
        (h j hmem.1 k hmem.2.1 p hmem.2.2)
      exact ⟨M, fun _ _ _ => hM⟩
    · exact ⟨fun _ => 0, fun hj hk hp => (hmem ⟨hj, hk, hp⟩).elim⟩
  choose major hmajor using h'
  exact ⟨major, fun j hj k hk p hp => hmajor j k p hj hk hp⟩

end CoulombCutoff
