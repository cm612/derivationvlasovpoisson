module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.GtEdgeCost
public import ChaosF.Section4.Proofs.FreeForestTail

/-! # Large groups (`GtBig`)

The labels whose group has more than `100` members are at most `p` in number, outside
probability `exp(-(a+1)p)`. This is `free_forest_tail` (a general symmetric measurable relation
with mean bound `N^(-b)`) applied to `Linked`, whose one-mark cost is `N^(-1-1/25)` by
`gt_linked_cost`. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

set_option maxHeartbeats 400000 in
/-- Labels in groups with more than `100` members are at most `p`, outside probability
`exp(-(a+1)p)`. -/
theorem gg_big (T pad Cf cf a : ℝ) (ha : 0 < a) : ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ,
    BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G,
        ((univ.filter fun i => 100 < (group φ t₀ Z i).card).card : ℝ) ≤ likelihoodScale N := by
  by_cases hpad : 0 < pad
  swap
  · exact ⟨0, fun f hf => absurd hf.pad_pos hpad⟩
  obtain ⟨C, hC, Nc, hcost⟩ := gt_linked_cost T pad Cf cf
  have hneg : 0 < -eH := by unfold eH eta; norm_num
  obtain ⟨N1, hN1⟩ := sp_absorb C (1 / 150) (by norm_num)
  obtain ⟨N2, hN2⟩ := sp_absorb (6 / pad) (-eH) hneg
  obtain ⟨N3, hN3⟩ := free_forest_tail (α := Phase) (a + 1) (31 / 30) (101 / 100) (by linarith) (by norm_num)
    (by norm_num) 100 (by norm_num)
  refine ⟨Nc + N1 + N2 + N3 + 2, ?_⟩
  intro f hf φ hφ N hN hN2' t₀ ht
  have hT : 0 < T := hf.T_pos
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hH : 2 * sc eH N < pad := by
    have h1 := sp_small_sc pad hpad N (by omega) (hN2 N (by omega))
    linarith
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw f t₀) :=
    (dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht)).1
  have hprodN : RepulsiveChaos.productLaw f t₀ N =
      Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t₀) := (dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hf.pad_pos ht)).2 N
  have hmean : ∀ x : Phase, RepulsiveChaos.markLaw f t₀ {y | Linked φ N t₀ x y} ≤
      ENNReal.ofReal ((N : ℝ) ^ (-(31 / 30 : ℝ))) := by
    intro x
    refine (hcost f hf φ hφ N (by omega) hN2' t₀ ht x).trans (ENNReal.ofReal_le_ofReal ?_)
    have hC' : C ≤ (N : ℝ) ^ (1 / 150 : ℝ) := hN1 N (by omega)
    have hpow : (N : ℝ) ^ (-(31 / 30 : ℝ)) = (N : ℝ) ^ (1 / 150 : ℝ) * (N : ℝ) ^ (-1 - 1 / 25 : ℝ) := by
      rw [← Real.rpow_add hn]
      congr 1
      norm_num
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hn.le _)
  obtain ⟨G, hG, hGc, hZ⟩ := hN3 N (by omega) hN2' (RepulsiveChaos.markLaw f t₀)
    (fun x y => Linked φ N t₀ x y) (gt_linked_measurable T pad f φ hφ hpad hT t₀ ht N hH)
    (fun x y => gt_linked_comm φ N t₀ x y) hmean
  refine ⟨G, ⟨hG, ?_⟩, ?_⟩
  · rw [hprodN]
    simpa only [one_mul] using hGc
  · intro Z hGZ
    exact hZ Z hGZ

end ChaosF.Proofs
