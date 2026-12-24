module

public import ChaosF.Section7.Proofs.SignedAverageTail

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-- A conditional concentration bound on the independent source colour
gives a tail on the original weighted impulse cost. The receiver-side
good conditions may depend on the first colour; the original array is
tested only on the supplied good event. -/
theorem signed_conditional_colour_cost {ι α κ : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace κ]
    (μ : Measure α) [IsProbabilityMeasure μ] (ρ : Measure κ) [IsProbabilityMeasure ρ]
    (p : κ → ι → Prop) [∀ c, DecidablePred (p c)]
    (G : Set (ι → α)) (hG : MeasurableSet G) (F : (ι → α) → κ → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) (Y : (ι → α) → ℝ≥0∞)
    (C T M ε δ : ℝ≥0∞) (hδ : δ ≠ 0) (hδtop : δ ≠ ∞)
    (hcap : ∀ Z∈G, ∀ c, F Z c ≤ M)
    (havg : ∀ Z∈G, Y Z ≤ C*(∫⁻ c, F Z c ∂ρ))
    (hcond : ∀ c (v : {i // p c i} → α),
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (p c)
      (Measure.pi fun _ : {i // ¬p c i} => μ)
        {w | e.symm (v,w) ∈ G ∧ T < F (e.symm (v,w)) c} ≤ ε) :
    (Measure.pi fun _ : ι => μ) (G ∩ {Z | C*(T+M*δ) < Y Z}) ≤ ε/δ := by
  let ν := Measure.pi fun _ : ι => μ
  have htail (c : κ) : ν (G ∩ {Z | T < F Z c}) ≤ ε := by
    let E := G ∩ {Z | T < F Z c}
    have hF' : Measurable (fun Z => F Z c) := hF.comp (measurable_id.prodMk measurable_const)
    have hE : MeasurableSet E := hG.inter (measurableSet_lt measurable_const hF')
    have htest := signed_fibre_laplace μ (p c) E hE (1 : (ι → α) → ℝ≥0∞)
      measurable_const ε (fun v => by
        let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) (p c)
        let S := {w | e.symm (v,w)∈E}
        have hS : MeasurableSet S := (e.symm.measurable.comp
          (measurable_const.prodMk measurable_id)) hE
        have he : (fun w : {i // ¬p c i} → α => E.indicator (1 : (ι → α) → ℝ≥0∞) (e.symm (v,w))) =
            S.indicator 1 := by
          funext w
          by_cases hw : e.symm (v,w) ∈ E <;> simp [S,hw]
        change (∫⁻ w, E.indicator (1 : (ι → α) → ℝ≥0∞) (e.symm (v,w)) ∂_) ≤ ε
        rw [he,lintegral_indicator_one hS]
        exact hcond c v)
    change (∫⁻ _ in E, (1 : ℝ≥0∞) ∂ν) ≤ ε at htest
    rw [lintegral_const,Measure.restrict_apply_univ,one_mul] at htest
    exact htest
  refine (measure_mono (show G ∩ {Z | C*(T+M*δ) < Y Z} ⊆
    G ∩ {Z | T+M*δ < ∫⁻ c, F Z c ∂ρ} from ?_)).trans
      (signed_average_bounded_tail ν ρ G hG F hF T M ε δ hδ hδtop hcap htail)
  rintro Z ⟨hZ,hY⟩
  refine ⟨hZ,?_⟩
  change T+M*δ < ∫⁻ c, F Z c ∂ρ
  exact lt_of_not_ge fun h => hY.not_ge ((havg Z hZ).trans (mul_le_mul_of_nonneg_left h bot_le))

end ChaosF.S7
