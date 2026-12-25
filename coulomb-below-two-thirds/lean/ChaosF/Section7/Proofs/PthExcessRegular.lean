module

public import ChaosF.Section7.RestartDefs

@[expose] public section

namespace ChaosF.Proofs
open S6 S7 Classical

/-- Charge marker excess to regular contributions and to the exceptional near or slow labels. -/
theorem pth_excess_regular {N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (X : Config N)
    (S₀ S : Finset (Fin N)) (i j : Fin N) (D W : Fin N → ℝ) (A B Λ : ℝ) (Near : Prop)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (_hl : 0 ≤ Λ) (hd : ∀ k, 0 ≤ D k) (hw : ∀ k, 0 ≤ W k)
    (hm : ∀ k ∈ (S.erase i).erase j, 0 < D k →
      Marked' F L b X i k ∧ scRf N ≤ L.I.pr F.E b (X j) (X k))
    (hc : ∀ k ∈ (S.erase i).erase j, D k ≤ B)
    (hf : ¬ Near → ∀ k ∈ (S.erase i).erase j, 0 < D k →
      (L.Outer → ¬ (SlowAt F L b X S₀ i ∨ SlowAt F L b X S₀ k)) → D k ≤ A * W k)
    (hdeg : ((((S.erase i).erase j).filter (Marked' F L b X i)).card : ℝ) ≤ Λ) :
    (∑ k ∈ (S.erase i).erase j, D k) ≤
      A * (∑ k ∈ ((S.erase i).erase j).filter
        (fun k => Marked' F L b X i k ∧ scRf N ≤ L.I.pr F.E b (X j) (X k)), W k) +
      B * (if L.Outer then ((((S.erase i).erase j).filter
        (fun k => Marked' F L b X i k ∧ (SlowAt F L b X S₀ i ∨ SlowAt F L b X S₀ k))).card : ℝ) else 0) +
      B * Λ * (if Near then 1 else 0) := by
  let E := (S.erase i).erase j
  let M := Marked' F L b X i
  let P := fun k => M k ∧ scRf N ≤ L.I.pr F.E b (X j) (X k)
  let Q := fun k => M k ∧ (SlowAt F L b X S₀ i ∨ SlowAt F L b X S₀ k)
  let f := fun k => if P k then A * W k else 0
  let g := fun k => if L.Outer then (if Q k then B else 0) else 0
  have hz k (h : ¬ 0 < D k) : D k = 0 := le_antisymm (le_of_not_gt h) (hd k)
  have hsumf : (∑ k ∈ E, f k) = A * ∑ k ∈ E.filter P, W k := by
    unfold f
    rw [← Finset.sum_filter, Finset.mul_sum]
  have hsumg : (∑ k ∈ E, g k) = B * (if L.Outer then ((E.filter Q).card : ℝ) else 0) := by
    unfold g
    by_cases h : L.Outer
    · simp only [ite_eq_left h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · simp [h]
  change (∑ k ∈ E, D k) ≤ A * (∑ k ∈ E.filter P, W k) +
    B * (if L.Outer then ((E.filter Q).card : ℝ) else 0) + B * Λ * (if Near then 1 else 0)
  by_cases hNear : Near
  · rw [ite_eq_left hNear, mul_one]
    have hsum : (∑ k ∈ E, D k) ≤ B * ((E.filter M).card : ℝ) := by
      calc
        _ ≤ ∑ k ∈ E, if M k then B else 0 := by
          refine Finset.sum_le_sum fun k hk => ?_
          by_cases hD : 0 < D k
          · have hkM : M k := (hm k hk hD).1
            rw [ite_eq_left hkM]
            exact hc k hk
          · rw [hz k hD]
            split <;> positivity
        _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine (hsum.trans (mul_le_mul_of_nonneg_left hdeg hb)).trans ?_
    refine le_add_of_nonneg_left (add_nonneg
      (mul_nonneg ha (Finset.sum_nonneg fun k _ => hw k)) (mul_nonneg hb ?_))
    split <;> positivity
  · rw [ite_eq_right hNear, mul_zero, add_zero, ← hsumf, ← hsumg, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hf₀ : 0 ≤ f k := by unfold f; split <;> positivity [hw k]
    have hg₀ : 0 ≤ g k := by
      unfold g
      split
      · split <;> positivity
      · exact le_rfl
    by_cases hD : 0 < D k
    · have hkP : P k := hm k hk hD
      by_cases hslow : L.Outer ∧ Q k
      · have hgB : g k = B := by unfold g; rw [ite_eq_left hslow.1, ite_eq_left hslow.2]
        rw [hgB]
        exact (hc k hk).trans (le_add_of_nonneg_left hf₀)
      · have hslow' (ho : L.Outer) : ¬ (SlowAt F L b X S₀ i ∨ SlowAt F L b X S₀ k) :=
          fun h => hslow ⟨ho, hkP.1, h⟩
        have hfk : f k = A * W k := by unfold f; rw [ite_eq_left hkP]
        rw [hfk]
        exact (hf hNear k hk hD hslow').trans (le_add_of_nonneg_right hg₀)
    · rw [hz k hD]
      exact add_nonneg hf₀ hg₀

end ChaosF.Proofs
