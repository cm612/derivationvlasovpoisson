module

public import RepulsiveChaos.Restart.Variation.Assembly.ColourEvents

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set Finset Classical

/-- (VF3) Events of the whole statement: the profile holds on the intersection of six events
of confidence `a₀+1`, which is `SampleGood δ a₀ 1`. -/
theorem vt11_events (δ σ T pad Cdata cdata a₀ Csh ball' C₁ : ℝ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (ha₀ : 0 < a₀) (hCsh : 0 < Csh)
    (hball : 8 ≤ ball') (hC₁ : 0 < C₁) :
    ∃ B Cb : ℝ, 0 < B ∧ 0 < Cb ∧ ∃ Kb : ℕ, ∀ (Cdel : ℝ) (Kdel : ℕ), 0 < Cdel →
      ∃ η₅ η₆ : ℝ, 0 < η₅ ∧ 0 < η₆ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ)
      (back late : Bool) (sh : RestartShell), N₀ ≤ N →
      VTSetting δ σ T pad Cdata cdata Csh tuning N f φ a b sh →
      ∃ (G : Set (Config N)) (GJ : Finset (Fin N) → Set (Config N)), SampleGood δ a₀ 1 (productLaw f b N) G ∧
        ∀ Z ∈ G, ∃ S₀ : Finset (Fin N),
          VTProfile δ σ f φ a b back late sh ball' B C₁ Cb Kb (δ/24) η₅ η₆
            (Cb*logScale N^Kb*likelihoodScale δ N+Cdel*logScale N^Kdel*likelihoodScale δ N) GJ Z S₀ := by
  obtain ⟨B, Cb, hB, hCb, Kb, N₁, hV1⟩ :=
    vt11_base_events δ σ T pad Cdata cdata a₀ Csh ball' tuning ht hδ hδ' hσ hσ' ha₀ hCsh hball
  obtain ⟨N₃, hN₃⟩ := sampleGood_six δ hδ hδ' a₀ ha₀
  refine ⟨B, Cb, hB, hCb, Kb, fun Cdel Kdel hCdel => ?_⟩
  obtain ⟨η₅, η₆, hη₅, hη₆, N₂, hV2⟩ :=
    vt11_colour_events δ σ T pad Cdata cdata a₀ Csh ball' B C₁ Cb Cdel Kb Kdel tuning hδ hδ' hσ hσ' ha₀
      hCsh hball hB hC₁ hCb hCdel
  refine ⟨η₅, η₆, hη₅, hη₆, max N₁ (max N₂ N₃), ?_⟩
  intro N f φ a b back late sh hN hVS
  have hN' := hN
  simp only [max_le_iff] at hN'
  obtain ⟨hN1', hN23⟩ := hN'
  obtain ⟨hN2', hN3⟩ := hN23
  obtain ⟨G₀, GJ, S₀, hG₀, hGJ, hV1pred⟩ := hV1 N f φ a b back late sh hN1' hVS
  obtain ⟨Gc, Gp, hGc, hGp, hGcard, hGcols⟩ := hV2 N f φ a b back late sh hN2' hVS GJ hGJ
  have hsix := hN₃ N hN3 (productLaw f b N) G₀ Gc Gp Gp Gp Gp hG₀ hGc hGp hGp hGp hGp
  refine ⟨G₀ ∩ Gc ∩ Gp ∩ Gp ∩ Gp ∩ Gp, GJ, hsix, ?_⟩
  intro Z hZ
  obtain ⟨⟨⟨⟨⟨hZ0, hZc⟩, hZp⟩, -⟩, -⟩, -⟩ := hZ
  refine ⟨S₀ Z, ⟨hV1pred Z hZ0, hGcard Z hZc, ?_⟩⟩
  intro S hS
  exact hGcols Z hZp S hS

end RepulsiveChaos.VariationAssembly
