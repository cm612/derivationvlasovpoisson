module

public import ChaosF.Section7.Proofs.SignedPlacementEnvelope
public import ChaosF.Section7.Proofs.SignedTubeCatalogue

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Classical ChaosF.Proofs

noncomputable def signedBoxedTest (U X : Set Phase) : Set Phase := U ∩ X

/-- Restrict the one-class envelope to the source box. Its uniform
geometry is needed only on that box; its product-law moment still
uses the original measure of the sources. -/
theorem signed_boxed_replacement_class {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : ChaosData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : RepulsiveChaos.ReferenceFlow T pad f φ) {s a b y u : ℝ}
    (hs : s ∈ paddedWindow T pad) (hab : Icc a b ⊆ paddedWindow T pad) (hle : a ≤ b)
    (hsmall : Cf*(b-a)^2 ≤ 1/4) (hy : 0 < y) (hu : 0 < u) (hyu : y ≤ (b-a)*u)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw f s)
    {ι : Type*} [Fintype ι] (X : Set Phase) (hX : MeasurableSet X) (x : ι → Phase) (π : ι → ℝ) (hπ : ∀ i, 0 ≤ π i)
    (N q W B cap : ℝ) (hN : 0 ≤ N) (hq : 0 ≤ q) (hNq : N*q=1)
    (hW : ∑ i, π i ≤ W) (hW0 : 0 ≤ W) (hB : 0 ≤ B) (hc : 0 ≤ cap) :
    let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*(b-a)
    let hit := fun z i => ∃ t∈Icc a b, ‖(φ t s (x i)).1-(φ t s z).1‖ ≤ y ∧
      ‖(φ t s (x i)).2-(φ t s z).2‖ ≤ u
    let hit' := fun z i => ∃ t∈Icc a b, ‖(φ t s (x i)).1-(φ t s z).1‖ ≤ 3*y ∧
      ‖(φ t s (x i)).2-(φ t s z).2‖ ≤ 3*u
    (∀ z∈X, ∑ i∈Finset.univ.filter (hit' z), π i ≤ W*(l*y^2*u*min 1 (u^3))+B) →
    ∃ D : Phase → ℝ, Measurable D ∧
      (∀ z, 0 ≤ D z) ∧
      (∀ z∈X, min cap (q/(y*u))*(∑ i∈Finset.univ.filter (hit z), π i) ≤ D z) ∧
      (∀ z, D z ≤ W*q*l*y*min 1 (u^3)+B*min cap (q/(y*u))) ∧
      N*(∫ z, D z^2 ∂μ) ≤ q*l*W*(W*l*y^2+B) := by
  classical
  let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*(b-a)
  let S := fun i => signedBoxedTest (signedTubeTest φ s a b y u (x i)) X
  have hl : 0 ≤ l := by
    unfold l
    have := coarseMassK_nonneg Cf cf hf.C_pos.le
    have := hf.C_pos
    have := sub_nonneg.mpr hle
    positivity
  let hit := fun z i => ∃ t∈Icc a b, ‖(φ t s (x i)).1-(φ t s z).1‖ ≤ y ∧
      ‖(φ t s (x i)).2-(φ t s z).2‖ ≤ u
  let hit' := fun z i => ∃ t∈Icc a b, ‖(φ t s (x i)).1-(φ t s z).1‖ ≤ 3*y ∧
      ‖(φ t s (x i)).2-(φ t s z).2‖ ≤ 3*u
  dsimp only
  intro hgeom
  have hSm (i) : MeasurableSet (S i) := (signed_tube_test_meas hφ hs hab hle (x i)).inter hX
  have hprob (i) : μ.real (S i) ≤ l*y^2*u*min 1 (u^3) := by
    refine (measureReal_mono inter_subset_left).trans
      ((signed_tube_test_probability hf hφ hs hab hsmall hy hu hyu μ K hK hμ (x i)).trans_eq ?_)
    unfold l
    ring
  have hsub (z) : Finset.univ.filter (fun i => z∈S i) ⊆ Finset.univ.filter (hit' z) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, signed_tube_test_subset_larger_hit hy hu (x i)
      (Finset.mem_filter.mp hi).2.1⟩
  have hm (z) : (∑ i∈Finset.univ.filter (fun i => z∈S i), π i) ≤ W*(l*y^2*u*min 1 (u^3))+B :=
    by
      by_cases hz : z∈X
      · exact (Finset.sum_le_sum_of_subset_of_nonneg (hsub z) (fun i _ _ => hπ i)).trans (hgeom z hz)
      · have hempty : Finset.univ.filter (fun i => z∈S i) = ∅ := by
          ext i
          simp [S,signedBoxedTest,hz]
        rw [hempty,Finset.sum_empty]
        have hu' : 0 ≤ min 1 (u^3) := le_min zero_le_one (by positivity)
        positivity
  let D := fun z => min cap (q/(y*u))*(∑ i∈Finset.univ.filter (fun i => z∈S i), π i)
  obtain ⟨hDm,hD0,hDcap,hVar⟩ :=
    signed_envelope_from_placement μ S hSm π hπ N q W B l y u cap hN hq hNq hW hW0 hB hl hy hu hc hprob hm
  refine ⟨D,hDm,hD0,?_ ,hDcap,hVar⟩
  intro z hz
  apply mul_le_mul_of_nonneg_left _ (le_min hc (by positivity))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hπ i)
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  exact ⟨signed_tube_hit_subset_test hf.toRepulsive hφ hs hab hle hy hu hyu hsmall (x i)
    (Finset.mem_filter.mp hi).2,hz⟩

end ChaosF.S7
