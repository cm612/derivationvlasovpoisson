module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

/-! # Closed level bands of a convex function on an interval -/

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- The preimage of a closed band under a continuous monotone or antitone
function is either empty or a closed interval. -/
private lemma out_affine_band_side {a b r R : ℝ} (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    ∃ S : Finset (ℝ × ℝ), S.card ≤ 1 ∧
      (∀ p ∈ S, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ ∀ t ∈ Icc p.1 p.2, f t ∈ Icc r R) ∧
      ∀ t ∈ Icc a b, f t ∈ Icc r R → ∃ p ∈ S, t ∈ Icc p.1 p.2 := by
  classical
  let K := Icc a b ∩ f ⁻¹' Icc r R
  by_cases hK : K.Nonempty
  · have hc : IsCompact K := isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc) inter_subset_left
    have hlo := hc.isLeast_sInf hK
    have hhi := hc.isGreatest_sSup hK
    have ha : sInf K ∈ Icc a b := hlo.1.1
    have hb : sSup K ∈ Icc a b := hhi.1.1
    have hfa : f (sInf K) ∈ Icc r R := hlo.1.2
    have hfb : f (sSup K) ∈ Icc r R := hhi.1.2
    refine ⟨{(sInf K, sSup K)}, by simp, ?_, ?_⟩
    · intro p hp
      obtain rfl := Finset.mem_singleton.mp hp
      refine ⟨ha.1, hlo.2 hhi.1, hb.2, ?_⟩
      intro t ht
      have hs : t ∈ Icc a b := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      rcases hm with hm | hm
      · exact ⟨hfa.1.trans (hm ha hs ht.1), (hm hs hb ht.2).trans hfb.2⟩
      · exact ⟨hfb.1.trans (hm hs hb ht.2), (hm ha hs ht.1).trans hfa.2⟩
    · intro t ht hft
      have htK : t ∈ K := ⟨ht, hft⟩
      exact ⟨(sInf K, sSup K), Finset.mem_singleton_self _, ⟨hlo.2 htK, hhi.2 htK⟩⟩
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro t ht hft
    exact (hK ⟨t, ht, hft⟩).elim

/-- On each side of a minimum a convex function is monotone, so a closed level
band can be covered by at most two intervals contained in that band. -/
theorem out_affine_band {a b r R : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (hc : ConvexOn ℝ (Icc a b) f) :
    ∃ S : Finset (ℝ × ℝ), S.card ≤ 2 ∧
      (∀ p ∈ S, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ ∀ t ∈ Icc p.1 p.2, f t ∈ Icc r R) ∧
      ∀ t ∈ Icc a b, f t ∈ Icc r R → ∃ p ∈ S, t ∈ Icc p.1 p.2 := by
  classical
  obtain ⟨c, hc', hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hf
  have hleft : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc'.2
  have hright : Icc c b ⊆ Icc a b := Icc_subset_Icc hc'.1 le_rfl
  have hml : AntitoneOn f (Icc a c) := by
    intro u hu v hv huv
    have h := hc.le_max_of_mem_Icc (hleft hu) hc' ⟨huv, hv.2⟩
    simpa only [max_eq_left (hmin (hleft hu))] using h
  have hmr : MonotoneOn f (Icc c b) := by
    intro u hu v hv huv
    have h := hc.le_max_of_mem_Icc hc' (hright hv) ⟨hu.1, huv⟩
    simpa only [max_eq_right (hmin (hright hv))] using h
  obtain ⟨L, hL, hLp, hLc⟩ := out_affine_band_side (r := r) (R := R) f (hf.mono hleft) (Or.inr hml)
  obtain ⟨U, hU, hUp, hUc⟩ := out_affine_band_side (r := r) (R := R) f (hf.mono hright) (Or.inl hmr)
  refine ⟨L ∪ U, (Finset.card_union_le _ _).trans (Nat.add_le_add hL hU), ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hLp p hp
      exact ⟨h₁, h₂, h₃.trans hc'.2, h₄⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hUp p hp
      exact ⟨hc'.1.trans h₁, h₂, h₃, h₄⟩
  · intro t ht hft
    rcases le_total t c with htc | hct
    · obtain ⟨p, hp, htp⟩ := hLc t ⟨ht.1, htc⟩ hft
      exact ⟨p, Finset.mem_union.mpr (Or.inl hp), htp⟩
    · obtain ⟨p, hp, htp⟩ := hUc t ⟨hct, ht.2⟩ hft
      exact ⟨p, Finset.mem_union.mpr (Or.inr hp), htp⟩

end ChaosF.Proofs
