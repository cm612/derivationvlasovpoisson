module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.SoftUniform.T1aFrame

/-! # Restriction of the classical and regularity hypotheses to a shorter interval (prefix `sdy_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- A classical Vlasov solution on `[0,T0]` is a classical solution on `[0,T]` for `0 < T ≤ T0`. -/
theorem sdy_classical_mono {K : Pos → Pos} {T0 T : ℝ} {g : ℝ → Phase → ℝ}
    (hc : IsClassicalVlasovWithKernelOnInterval K T0 g) (hT : 0 < T) (hTT : T ≤ T0) :
    IsClassicalVlasovWithKernelOnInterval K T g where
  contDiffOn := hc.contDiffOn.mono
    (prod_mono (Icc_subset_Icc le_rfl hTT) subset_rfl)
  integrable := fun t ht => hc.integrable t ⟨ht.1, ht.2.trans hTT⟩
  spatialDensity_integrable := fun t ht x => hc.spatialDensity_integrable t ⟨ht.1, ht.2.trans hTT⟩ x
  field_integrable := fun t ht x => hc.field_integrable t ⟨ht.1, ht.2.trans hTT⟩ x
  equation := by
    intro t ht z
    have hsub : softTimeInterval T ×ˢ (Set.univ : Set Phase) ⊆
        softTimeInterval T0 ×ˢ (Set.univ : Set Phase) :=
      prod_mono (Icc_subset_Icc le_rfl hTT) subset_rfl
    have hmem : (t, z) ∈ softTimeInterval T ×ˢ (Set.univ : Set Phase) := ⟨ht, trivial⟩
    have hU : UniqueDiffWithinAt ℝ (softTimeInterval T ×ˢ (Set.univ : Set Phase)) (t, z) :=
      ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) (t, z) hmem
    have hD : DifferentiableWithinAt ℝ (fun p : ℝ × Phase => g p.1 p.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) (t, z) :=
      hc.contDiffOn.differentiableOn one_ne_zero (t, z) (hsub hmem)
    rw [fderivWithin_subset hsub hU hD]
    exact hc.equation t ⟨ht.1, ht.2.trans hTT⟩ z

/-- The regularity package of a profile on `[0,T0]` restricts to `[0,T]`. -/
theorem sdy_regularity_mono {T0 T : ℝ} {g : ℝ → Phase → ℝ}
    (hg : SoftRegularity T0 g) (hTT : T ≤ T0) : SoftRegularity T g where
  joint_contDiff := hg.joint_contDiff.mono (prod_mono (Icc_subset_Icc le_rfl hTT) subset_rfl)
  slice_contDiff := fun t ht => hg.slice_contDiff t ⟨ht.1, ht.2.trans hTT⟩
  rapid_decay := fun j hj k => by
    obtain ⟨C, hC0, hC⟩ := hg.rapid_decay j hj k
    exact ⟨C, hC0, fun t ht z => hC t ⟨ht.1, ht.2.trans hTT⟩ z⟩

/-- The uniform regularity of a regularised family restricts to `[0,T]` for each member. -/
theorem sdy_regularity_of_uniform {T0 T : ℝ} {g : ℕ → ℝ → Phase → ℝ}
    (hg : SoftUniformRegularity T0 g) (N : ℕ) (hTT : T ≤ T0) : SoftRegularity T (g N) where
  joint_contDiff := (hg.joint_contDiff N).mono
    (prod_mono (Icc_subset_Icc le_rfl hTT) subset_rfl)
  slice_contDiff := fun t ht => hg.slice_contDiff N t ⟨ht.1, ht.2.trans hTT⟩
  rapid_decay := fun j hj k => by
    obtain ⟨C, hC0, hC⟩ := hg.rapid_decay j hj k
    exact ⟨C, hC0, fun t ht z => hC N t ⟨ht.1, ht.2.trans hTT⟩ z⟩

end RieszChaos.ProofsB
