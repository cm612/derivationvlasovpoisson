module
public import RieszChaos.ProofsB.InfoData.VariantInformationDatum
public import RieszChaos.ProofsB.InfoData.PerturbParamFamilyLip

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- Restrict a true variant classical solution to a smaller positive
observation interval, with the same characteristic and initial datum. -/
theorem w1_variant_classical_restrict {α ρ T U : ℝ} {χ : ℝ→ℝ} {f : ℝ→Phase→ℝ}
    (hT : 0<T) (hTU : T≤U) (hf : IsVariantClassicalVlasovOn α ρ χ U f) :
    IsVariantClassicalVlasovOn α ρ χ T f := by
  have hsub : fixedTimeInterval T⊆fixedTimeInterval U := Icc_subset_Icc le_rfl hTU
  have hsub' := Set.prod_mono hsub (Subset.rfl : (Set.univ : Set Phase)⊆_)
  refine ⟨hf.contDiffOn.mono hsub',fun t ht=>hf.integrable t (hsub ht),
    fun t ht=>hf.spatialDensity_integrable t (hsub ht),
    fun t ht=>hf.field_integrable t (hsub ht),?_⟩
  intro t ht z
  have hu : UniqueDiffOn ℝ (fixedTimeInterval T ×ˢ (Set.univ:Set Phase)) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hm : (t,z)∈fixedTimeInterval T ×ˢ (Set.univ:Set Phase) := ⟨ht,mem_univ _⟩
  rw [fderivWithin_subset hsub' (hu (t,z) hm)
    (hf.contDiffOn.differentiableOn (by norm_num) (t,z) (hsub' hm))]
  exact hf.equation t (hsub ht) z

theorem w1_variant_finite_datum_restrict {M : ℕ} {T U : ℝ} {α ρ : ℕ→ℝ} {χ : ℝ→ℝ}
    {x : VariantDatumRaw} (hT : 0<T) (hTU : T≤U) (hx : IsFiniteVariantDatum M U α ρ χ x) :
    IsFiniteVariantDatum M T α ρ χ x := by
  have hs : fixedTimeInterval T⊆fixedTimeInterval U := Icc_subset_Icc le_rfl hTU
  have hres {g : ℝ→Phase→Pos} (h : FixedBoundedLipschitzOn U g) : FixedBoundedLipschitzOn T g := by
    obtain ⟨⟨R,hR,hb⟩,⟨K,hK,hL⟩⟩ := h
    exact ⟨⟨R,hR,fun t ht z=>hb t (hs ht) z⟩,⟨K,hK,fun t ht z w=>hL t (hs ht) z w⟩⟩
  refine ⟨⟨hT,hx.initial_eq,fun N hN t ht z=>hx.positive N hN t (hs ht) z,
    fun N hN=>w1_variant_classical_restrict hT hTU (hx.classical N hN),
    fun N hN t ht=>hx.mass_one N hN t (hs ht),
    fun N hN=>hres (hx.field_boundedLipschitz N hN),
    fun N hN=>hres (hx.score_boundedLipschitz N hN),hx.flows⟩,
    hx.contDiff_initial,fun N hN t ht=>hx.contDiff_time N hN t (hs ht),?_⟩
  intro j hj k
  obtain ⟨C,hC,H⟩ := hx.rapid_decay j hj k
  exact ⟨C,hC,fun N hN t ht z=>H N hN t (hs ht) z⟩

end RieszChaos.ProofsB
