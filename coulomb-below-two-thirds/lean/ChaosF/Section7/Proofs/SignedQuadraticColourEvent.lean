module

public import ChaosF.Section7.Proofs.SignedConditionalColour
public import ChaosF.Section7.Proofs.SignedSourceFibre

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ENNReal

/-- Apply the conditional Huber source tail on every positive-weight
first-colour fibre, and then average over colours. The envelope only
needs to be supplied when the fibre meets the geometrically good
event. -/
theorem signed_quadratic_colour_event {ι κ α γ : Type*} [Fintype ι] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace κ]
    (μ : Measure α) [IsProbabilityMeasure μ] (ρ : Measure κ) [IsProbabilityMeasure ρ]
    (p : κ → ι → Prop) [∀ c, DecidablePred (p c)]
    (X : ∀ c, ({i // p c i} → α) → γ → α → Phase)
    (π : ∀ c, ({i // p c i} → α) → γ → ℝ)
    (G : Set (ι → α)) (hG : MeasurableSet G)
    (F : (ι → α) → κ → ℝ≥0∞) (hF : Measurable (Function.uncurry F))
    (Y : (ι → α) → ℝ≥0∞)
    (C M δ : ℝ≥0∞) (hδ : δ ≠ 0) (hδtop : δ ≠ ∞)
    (cap t Θ : ℝ) (hcap : 0 < cap) (ht : 0 < t)
    (hGlobalCap : ∀ Z∈G, ∀ c, F Z c ≤ M)
    (hAvg : ∀ Z∈G, Y Z ≤ C*(∫⁻ c, F Z c ∂ρ))
    (hForm : ∀ c (v : {i // p c i} → α) (z : {i // ¬p c i} → α),
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (p c)
      let U := fun i x => rproj cap (X c v i x)
      F (e.symm (v,z)) c = ENNReal.ofReal
        (∑ i, π c v i*signedHuber cap ‖∑ j, (U i (z j)-∫ x, U i x ∂μ)‖))
    (hFibre : ∀ c (v : {i // p c i} → α),
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (p c)
      (∃ z : {i // ¬p c i} → α, e.symm (v,z)∈G) →
      ∃ σ V B : ℝ, ∃ D : α → ℝ,
        0 ≤ σ ∧ 0 < V ∧ 0 ≤ B ∧ Measurable D ∧
        (∀ i, Measurable (X c v i) ∧ Integrable (fun z => ‖X c v i z‖^2) μ ∧ 0 ≤ π c v i) ∧
        (∀ i, (Fintype.card {j // ¬p c j}:ℝ)*(∫ z, ‖X c v i z‖^2 ∂μ) ≤ σ^2) ∧
        (∀ z, 0 ≤ D z ∧ D z ≤ B) ∧
        (∀ z, (∑ i, π c v i*min cap ‖X c v i z‖) ≤ D z) ∧
        (Fintype.card {j // ¬p c j}:ℝ)*(4*∫ z, D z^2 ∂μ) ≤ V ∧
        (∑ i, π c v i)*(2*σ^2)+(2*cap)*(Real.sqrt (2*V*t)+(2*B)*t/3) ≤ Θ) :
    (Measure.pi fun _ : ι => μ) (G ∩ {Z | C*(ENNReal.ofReal Θ+M*δ) < Y Z}) ≤
      ENNReal.ofReal (Real.exp (-t))/δ := by
  classical
  refine signed_conditional_colour_cost μ ρ p G hG F hF Y C (ENNReal.ofReal Θ) M
    (ENNReal.ofReal (Real.exp (-t))) δ hδ hδtop hGlobalCap hAvg ?_
  intro c v
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (p c)
  by_cases hs : ∃ z : {i // ¬p c i} → α, e.symm (v,z)∈G
  · obtain ⟨σ,V,B,D,hσ,hV,hB,hD,hXm,hMom,hDcap,hDom,hVar,hΘ⟩ := hFibre c v hs
    have hTail := (signed_source_fibre_tails (κ:={i // ¬p c i}) μ (X c v)
      (fun i => (hXm i).1) (fun i => (hXm i).2.1) σ hσ hMom (π c v)
      (fun i => (hXm i).2.2) cap hcap D hD B hB hDcap hDom V t hV ht hVar).2.1
    refine (measure_mono ?_).trans hTail
    intro z hz
    have hval : ENNReal.ofReal Θ < F (e.symm (v,z)) c := hz.2
    have hForms := hForm c v z
    change F (e.symm (v,z)) c = _ at hForms
    rw [hForms] at hval
    exact hΘ.trans (le_of_lt (lt_of_not_ge fun hl => hval.not_ge (ENNReal.ofReal_le_ofReal hl)))
  · have he : {z | e.symm (v,z)∈G ∧ ENNReal.ofReal Θ < F (e.symm (v,z)) c} = ∅ := by
      ext z
      simp only [mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun hz => hs ⟨z,hz.1⟩
    change (Measure.pi fun _ : {i // ¬p c i} => μ)
      {z | e.symm (v,z)∈G ∧ _ < F (e.symm (v,z)) c} ≤ _
    rw [he,measure_empty]
    exact bot_le

end ChaosF.S7
