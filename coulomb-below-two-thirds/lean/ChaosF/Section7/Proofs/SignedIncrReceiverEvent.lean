module

public import ChaosF.Section7.Proofs.SignedEvents

@[expose] public section
namespace ChaosF.S7
open MeasureTheory Set S6
open scoped ENNReal

def signedReceiverGoodEvent {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ)
    (A : ℝ) (m₁ : ℕ) (C : ℝ) (m : ℕ) (c B : ℝ) : Set (Config N × (Fin N → Pos)) :=
  {p | (∀ i, ‖p.2 i‖ ≤ 1) ∧ ∃ S, signedWorks F L χ A m₁ C m c S p.1 p.2 ∧
    ∀ i∈S, ∑ j∈S.erase i, |incr F L χ p.1 (shift p.1 p.2) i j| ≤ B}

attribute [local irreducible] incr Pred.canon shift tiny

set_option maxHeartbeats 600000 in
theorem signed_receiver_good_event_measurable {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ)
    (A : ℝ) (m₁ : ℕ) (C : ℝ) (m : ℕ) (c B : ℝ) {pad Cf cf : ℝ}
    (hF : F.E.Good pad Cf cf) (hs : L.I.a ∈ Icc F.α F.θ)
    (hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad)
    (hMeas : ∀ i j : Fin N, Measurable (fun p : Config N × Config N => incr F L χ p.1 p.2 i j)) :
    MeasurableSet (signedReceiverGoodEvent F L χ A m₁ C m c B) := by
  classical
  let Ω := Config N × (Fin N → Pos)
  let U : Set Ω := {p | ∀ i, ‖p.2 i‖ ≤ 1}
  let g : Ω → Finset (Fin N) := fun p => F.canon L.I.a (shift p.1 p.2) A m₁
  let f (i j : Fin N) : Ω → ℝ := fun p => incr F L χ p.1 (shift p.1 p.2) i j
  have hU : MeasurableSet U := (unit_offsets_measurable N).preimage
    (measurable_snd : Measurable (Prod.snd : Ω → (Fin N → Pos)))
  have ht : Measurable (fun p : Ω => (p.1, shift p.1 p.2)) :=
    (measurable_fst : Measurable (Prod.fst : Ω → Config N)).prodMk (shift_joint_measurable N)
  have hf (i j : Fin N) : Measurable (f i j) := (hMeas i j).comp ht
  have hg (i : Fin N) : MeasurableSet {p | i ∈ g p} :=
    (canon_mem_measurable F hF (hwin hs) hwin A m₁ i).preimage (shift_joint_measurable N)
  let V (S : Finset (Fin N)) : Set Ω :=
    {p | (Sᶜ.card:ℝ) ≤ C*logScale N^m*likelihoodScale N} ∩
      (⋂ i : Fin N, {p | i∈S → i∈g p}) ∩
      {p | |∑ i∈S,∑ j∈S.filter (i < ·), f i j p| ≤ tiny L c} ∩
      (⋂ i : Fin N, {p | i∈S → ∑ j∈S.erase i, |f i j p| ≤ B})
  have hV (S : Finset (Fin N)) : MeasurableSet (V S) := by
    have hi (i : Fin N) : MeasurableSet {p | i∈S → i∈g p} := by
      by_cases h : i∈S
      · simpa only [h,true_implies] using hg i
      · simp [h]
    have hr (i : Fin N) : MeasurableSet {p | i∈S → ∑ j∈S.erase i, |f i j p| ≤ B} := by
      by_cases h : i∈S
      · simp only [h,true_implies]
        exact measurableSet_le
          (Finset.measurable_sum _ fun j _ => continuous_abs.measurable.comp (hf i j)) measurable_const
      · simp [h]
    have hs' : MeasurableSet {p | |∑ i∈S,∑ j∈S.filter (i < ·), f i j p| ≤ tiny L c} :=
      measurableSet_le (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hf i j)) measurable_const
    exact (((MeasurableSet.const _).inter (MeasurableSet.iInter hi)).inter hs').inter
      (MeasurableSet.iInter hr)
  have he : signedReceiverGoodEvent F L χ A m₁ C m c B = U ∩ ⋃ S, V S := by
    ext p
    simp only [signedReceiverGoodEvent,signedWorks,V,U,f,g,mem_setOf_eq,mem_inter_iff,mem_iUnion,
      mem_iInter,Finset.subset_iff]
    constructor
    · rintro ⟨hp,S,⟨hc,hs',ht'⟩,hr⟩
      exact ⟨hp,S,⟨⟨hc,hs'⟩,ht'⟩,hr⟩
    · rintro ⟨hp,S,⟨⟨hc,hs'⟩,ht'⟩,hr⟩
      exact ⟨hp,S,⟨hc,hs',ht'⟩,hr⟩
  rw [he]
  exact hU.inter (MeasurableSet.iUnion hV)

end ChaosF.S7
