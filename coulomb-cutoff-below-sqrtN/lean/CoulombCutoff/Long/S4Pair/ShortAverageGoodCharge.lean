module

public import CoulombCutoff.Long.S4Pair.ShortAverageGraphCharge
public import CoulombCutoff.Long.S4Pair.ShortAveragePairCost

/-! The short-average remainder after partition into one-body centering,
far/fast and very-slow rows, and near intermediate-speed pairs. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- The unweighted row split and the block encounter split can be used
simultaneously, with no consistency condition on the changing set of
omitted labels. Contributions to the heavy square need not be symmetric. -/
theorem shortAvg_good_shell_charge {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (shells : Finset κ) (S G : Finset ι)
    (A R K M F : κ → ι → ι → ℝ) (a d c : κ → ℝ)
    (hA : ∀ k ∈ shells,
      (∑ i, ∑ j ∈ Finset.univ.erase i, if i ∈ G ∧ j ∈ G then 0 else A k i j) ≤ a k)
    (hd : ∀ k ∈ shells, 0 ≤ d k) (hc : ∀ k ∈ shells, 0 ≤ c k)
    (hR0 : ∀ k ∈ shells, ∀ i j, 0 ≤ R k i j)
    (hRs : ∀ k ∈ shells, ∀ i j, R k i j = R k j i)
    (hR : ∀ k ∈ shells, ∀ i, ∑ j ∈ Finset.univ.erase i, R k i j ≤ d k)
    (hK0 : ∀ k ∈ shells, ∀ i j, 0 ≤ K k i j)
    (hKs : ∀ k ∈ shells, ∀ i j, K k i j = K k j i)
    (hK : ∀ k ∈ shells, ∀ i, ∑ j ∈ S.erase i, K k i j ≤ c k)
    (hK' : ∀ k ∈ shells, ∀ i ∈ S, ∑ j ∈ Finset.univ.erase i, K k i j ≤ c k)
    (hM0 : ∀ k ∈ shells, ∀ i j, 0 ≤ M k i j)
    (hM : ∀ k ∈ shells, ∀ i j, i ≠ j → M k i j ≤ K k i j)
    (hF : ∀ k ∈ shells, ∀ i j, i ≠ j → F k i j ≤ A k i j + R k i j + M k i j) :
    (∑ i, ∑ j ∈ Finset.univ.erase i,
      if i ∈ G ∧ j ∈ G then 0 else ∑ k ∈ shells, F k i j) ≤
      ∑ k ∈ shells, (a k + 2*(d k+c k)*(Gᶜ.card : ℝ) +
        ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ.erase i, M k i j) := by
  classical
  have hswap : ∀ i j : ι,
      (if i ∈ G ∧ j ∈ G then 0 else ∑ k ∈ shells, F k i j) =
      ∑ k ∈ shells, (if i ∈ G ∧ j ∈ G then 0 else F k i j) := by
    intro i j
    by_cases h : i ∈ G ∧ j ∈ G <;> simp [h]
  simp_rw [hswap]
  have hinner (i : ι) :
      (∑ j ∈ Finset.univ.erase i, ∑ k ∈ shells, if i ∈ G ∧ j ∈ G then 0 else F k i j) =
      ∑ k ∈ shells, ∑ j ∈ Finset.univ.erase i, if i ∈ G ∧ j ∈ G then 0 else F k i j := by
    rw [Finset.sum_comm]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  -- Move the outer particle sum past the finite shell sum.
  refine Finset.sum_le_sum fun k hk => ?_
  have hr := shortAvg_graph_omitted G (R k) (hd k hk) (show (0 : ℝ) ≤ 1 by norm_num)
    (hR0 k hk) (hRs k hk) (hR k hk) (R k) (fun i j _ => by rw [one_mul])
  have hm := shortAvg_graph_charge S G (K k) (M k) (hc k hk) (show (0 : ℝ) ≤ 1 by norm_num)
    (hK0 k hk) (hKs k hk) (hK k hk) (hK' k hk) (hM0 k hk)
    (fun i j hij => by simpa only [one_mul] using hM k hk i j hij)
  calc
    _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i,
      ((if i ∈ G ∧ j ∈ G then 0 else A k i j) +
        (if i ∈ G ∧ j ∈ G then 0 else R k i j) +
        (if i ∈ G ∧ j ∈ G then 0 else M k i j)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.1 hj).1.symm
      by_cases h : i ∈ G ∧ j ∈ G
      · simp [h]
      · simpa only [if_neg h] using hF k hk i j hij
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib]
      refine (add_le_add (add_le_add (hA k hk) hr) hm).trans ?_
      ring_nf
      exact le_rfl

/-- The heavy terms on any one block use the same exceptional vertices
for all shells. Summing measurable envelopes gives the product of their
squared count and the sum of the individual shell budgets. -/
theorem shortAvg_heavy_shell_budget {ι κ : Type*} [DecidableEq ι]
    (H : Finset ι) (F : Finset κ) {a b : ℝ}
    (major : κ → ι × ι → ℝ → ℝ≥0∞) (B : κ → ℝ≥0∞)
    (hmeas : ∀ k ∈ F, ∀ p ∈ H ×ˢ H, Measurable (major k p))
    (hbd : ∀ k ∈ F, ∀ p ∈ H ×ˢ H, (∫⁻ t in Icc a b, major k p t) ≤ B k) :
    Measurable (fun t => ∑ k ∈ F, ∑ p ∈ H ×ˢ H, major k p t) ∧
      (∫⁻ t in Icc a b, ∑ k ∈ F, ∑ p ∈ H ×ˢ H, major k p t) ≤
        (H.card : ℝ≥0∞)^2 * ∑ k ∈ F, B k := by
  classical
  have hk : ∀ k ∈ F, Measurable (fun t => ∑ p ∈ H ×ˢ H, major k p t) :=
    fun k hk => Finset.measurable_sum _ (hmeas k hk)
  refine ⟨Finset.measurable_sum _ hk, ?_⟩
  rw [lintegral_finsetSum (μ := volume.restrict (Icc a b)) F hk, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk₀ => ?_
  exact shortAvg_heavy_block_lintegral H
    (fun t => ∑ p ∈ H ×ˢ H, major k p t) (major k) (hmeas k hk₀) (hbd k hk₀)
    (fun _ _ => le_rfl)

end CoulombCutoff
