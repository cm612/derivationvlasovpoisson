module

public import RieszChaos.ProofsB.VariantSub.SmoothDatumFromCharts

/-! # Restrict the common physical solutions to the Fisher observation horizon -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped ContDiff

theorem variant_classical_restrict {T t a r : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (ht : 0<t) (htT : t≤T) (h : IsVariantClassicalVlasovOn a r χ T f) :
    IsVariantClassicalVlasovOn a r χ t f := by
  have hs : fixedTimeInterval t ⊆ fixedTimeInterval T := fun _ hq=>⟨hq.1,hq.2.trans htT⟩
  have hw : UniqueDiffOn ℝ (fixedTimeInterval t ×ˢ (univ : Set Phase)) :=
    (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
  refine ⟨h.contDiffOn.mono (prod_mono hs Subset.rfl),fun s hm=>h.integrable s (hs hm),
    fun s hm=>h.spatialDensity_integrable s (hs hm),fun s hm=>h.field_integrable s (hs hm),?_⟩
  intro s hm z
  have hmem : (s,z)∈fixedTimeInterval t ×ˢ (univ : Set Phase) := ⟨hm,mem_univ _⟩
  have hd := (h.contDiffOn.differentiableOn one_ne_zero (s,z) ⟨hs hm,mem_univ _⟩).hasFDerivWithinAt
  rw [(hd.mono (prod_mono hs Subset.rfl)).fderivWithin (hw (s,z) hmem)]
  exact h.equation s (hs hm) z

theorem variant_smooth_restrict {T t : ℝ} {α ρ : ℕ → ℝ} {χ : ℝ → ℝ} {x : VariantDatumRaw}
    (ht : 0<t) (htT : t≤T) (h : IsSmoothVariantDatum T α ρ χ x) :
    IsSmoothVariantDatum t α ρ χ x := by
  have hs : fixedTimeInterval t ⊆ fixedTimeInterval T := fun _ hq=>⟨hq.1,hq.2.trans htT⟩
  have cutV {f : ℝ→Phase→Pos} (hF : FixedBoundedLipschitzOn T f) : FixedBoundedLipschitzOn t f := by
    obtain ⟨⟨A,hA,HA⟩,⟨B,hB,HB⟩⟩ := hF
    exact ⟨⟨A,hA,fun s hm=>HA s (hs hm)⟩,⟨B,hB,fun s hm=>HB s (hs hm)⟩⟩
  refine ⟨⟨ht,h.initial_eq,fun N hN s hm=>h.positive N hN s (hs hm),
    fun N hN=>variant_classical_restrict ht htT (h.classical N hN),
    fun N hN s hm=>h.mass_one N hN s (hs hm),
    fun N hN=>cutV (h.field_boundedLipschitz N hN),fun N hN=>cutV (h.score_boundedLipschitz N hN),h.flows⟩,
    h.contDiff_initial,fun N hN s hm=>h.contDiff_time N hN s (hs hm),?_⟩
  intro j k
  obtain ⟨C,hC,HC⟩ := h.rapid_decay j k
  exact ⟨C,hC,fun N hN s hm=>HC N hN s (hs hm)⟩

theorem variant_smooth_fixed_of_constant {T : ℝ} {χ : ℝ → ℝ} {x : FixedDatumRaw}
    (h : IsSmoothVariantDatum T (fun _=>2) (fun _=>0) χ (variantDatumOfFixed x))
    (hFlow : ∀ N,IsRieszParticleFlow 2 (fixedDatumFlows x N)) :
    IsSmoothFixedDatum T x := by
  have h₂ : 2 ≤ (2:ℕ) := le_rfl
  refine ⟨⟨h.hT,h.initial_eq 2 h₂,h.positive 2 h₂,
    isVariantClassicalVlasovOn_zero_iff.mp (h.classical 2 h₂),h.mass_one 2 h₂,
    ?_,h.score_boundedLipschitz 2 h₂,hFlow⟩,h.contDiff_initial,h.contDiff_time 2 h₂,?_⟩
  · simpa only [variantRieszField_zero_cutoff,variantDatumProfile_ofFixed] using h.field_boundedLipschitz 2 h₂
  · intro j k
    obtain ⟨C,hC,HC⟩ := h.rapid_decay j k
    exact ⟨C,hC,HC 2 h₂⟩

end RieszChaos.ProofsB
