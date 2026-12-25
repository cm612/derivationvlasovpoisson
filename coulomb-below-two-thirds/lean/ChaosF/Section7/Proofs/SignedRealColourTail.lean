module
public import ChaosF.Section7.Proofs.SignedConditionalColour

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Pass a real-valued conditional tail with a fibre-dependent bound to
the grouped cost. A fibre that does not meet the selected good set has no
contribution; a fibre that does meet it only needs the formula there. -/
theorem signed_real_colour_tail {ι α κ : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace κ]
    (μ : Measure α) [IsProbabilityMeasure μ] (ρ : Measure κ) [IsProbabilityMeasure ρ]
    (p : κ → ι → Prop) [∀ c, DecidablePred (p c)]
    (G : Set (ι → α)) (hG : MeasurableSet G) (F : (ι → α) → κ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) (Y : (ι → α) → ℝ≥0∞)
    (C M ε δ : ℝ≥0∞) (hδ : δ ≠ 0) (hδtop : δ ≠ ∞) (Θ : ℝ)
    (hcap : ∀ Z∈G, ∀ c, F Z c ≤ M)
    (havg : ∀ Z∈G, Y Z ≤ C*(∫⁻ c, F Z c ∂ρ))
    (hcond : ∀ c (v : {i // p c i} → α),
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (p c)
      (∃ w : {i // ¬p c i} → α, e.symm (v,w)∈G) →
      ∃ D : ({i // ¬p c i} → α) → ℝ, ∃ θ : ℝ, θ ≤ Θ ∧
        (∀ w, e.symm (v,w)∈G → F (e.symm (v,w)) c = ENNReal.ofReal (D w)) ∧
        (Measure.pi fun _ : {i // ¬p c i} => μ) {w | θ ≤ D w} ≤ ε) :
    (Measure.pi fun _ : ι => μ) (G ∩ {Z | C*(ENNReal.ofReal Θ+M*δ) < Y Z}) ≤ ε/δ := by
  apply signed_conditional_colour_cost μ ρ p G hG F hF Y C (ENNReal.ofReal Θ) M ε δ
    hδ hδtop hcap havg
  intro c v
  dsimp only
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (p c)
  by_cases h : ∃ w : {i // ¬p c i} → α, e.symm (v,w)∈G
  · obtain ⟨D,θ,hθ,hD,hprob⟩ := hcond c v h
    refine (measure_mono (show {w | e.symm (v,w) ∈ G ∧
      ENNReal.ofReal Θ < F (e.symm (v,w)) c} ⊆ {w | θ ≤ D w} from ?_)).trans hprob
    rintro w ⟨hw,hlt⟩
    rw [hD w hw] at hlt
    exact hθ.trans (lt_of_not_ge fun hn => hlt.not_ge (ENNReal.ofReal_le_ofReal hn)).le
  · have he : {w | e.symm (v,w) ∈ G ∧ ENNReal.ofReal Θ < F (e.symm (v,w)) c} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun w hw => h ⟨w,hw.1⟩
    change (Measure.pi fun _ : {i // ¬p c i} => μ)
      {w | e.symm (v,w) ∈ G ∧ ENNReal.ofReal Θ < F (e.symm (v,w)) c} ≤ ε
    rw [he,measure_empty]
    exact bot_le

end ChaosF.S7
