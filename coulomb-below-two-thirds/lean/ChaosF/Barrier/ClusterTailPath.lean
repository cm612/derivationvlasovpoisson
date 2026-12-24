module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.Label
public import ChaosF.Barrier.Flow.Density

/-! # Section 13, B5 (cluster tail): the path of a good datum and the likelihood as a sum of labels.

`ct_entire_eq`: on `goodInitial`, every entire path from `Z` is the flow `t ↦ flow K t Z` (uniqueness clause of
`flow_general`).  `ct_flow_group`: `flow (-t) (flow t Z) = Z`.  `ct_likelihood_eq`: the likelihood on `goodInitial` is the sum
of the single-label terms `labelLog` along the flow (`likelihood_eq_sum_of`).  The uniqueness and semigroup clauses are
explicit hypotheses (the `flow_general` conclusion).  Helpers prefixed `ct_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter
open ChaosF

/-- Uniqueness: every entire path from a good datum is the flow. -/
theorem ct_entire_eq {N : ℕ} {K : Pos → Pos} {Z : Config N}
    (hu : ∀ Z : Config N, Z ∈ General.goodInitial K → ∃! γ, General.IsEntire K Z γ)
    (hZ : Z ∈ General.goodInitial K) {γ : ℝ → Config N} (hγ : General.IsEntire K Z γ) (t : ℝ) :
    γ t = General.flow K t Z := by
  obtain ⟨γ0, _, huniq⟩ := hu Z hZ
  have h1 : γ = γ0 := huniq γ hγ
  have h2 := huniq _ (bf_chosen_entire hZ)
  rw [h1]
  exact (congrFun h2 t).symm

/-- `flow (-t) (flow t Z) = Z` on the good set. -/
theorem ct_flow_group {N : ℕ} {K : Pos → Pos} (hsemi : ∀ s t (Z : Config N),
    General.flow K s (General.flow K t Z) = General.flow K (s + t) Z) (t : ℝ) (Z : Config N) :
    General.flow K (-t) (General.flow K t Z) = Z := by
  rw [hsemi, neg_add_cancel, bf_flow_zero]

/-- The likelihood on the good set is the sum of the single-label terms along the flow. -/
theorem ct_likelihood_eq (K : Pos → Pos) (N : ℕ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (hsemi : ∀ s t (Z : Config N), General.flow K s (General.flow K t Z) = General.flow K (s + t) Z)
    (h0 : ∀ z, 0 < f 0 z) (ht : ∀ z, 0 < f t z) (Z : Config N) (hZ : Z ∈ General.goodInitial K) :
    General.likelihood K f t Z = ∑ i, labelLog f t (Z i) (General.flow K t Z i) :=
  likelihood_eq_sum_of K N f t (fun Z hZ => bf_flow_good hZ t) (fun Z _ => ct_flow_group hsemi t Z)
    h0 ht Z hZ

end ChaosF.BarrierProofs
