module
public import RepulsiveChaos.Setting.Basic

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical
open scoped ENNReal

/-- Mix of two configurations: the coordinates in `I` from `Y`, the others from `Z'`. -/
def mixCopies {N : ℕ} (I : Finset (Fin N)) (Y Z' : Config N) : Config N :=
  fun k => if k ∈ I then Y k else Z' k

theorem mixCopies_measurable {N : ℕ} (I : Finset (Fin N)) :
    Measurable (fun p : Config N × Config N => mixCopies I p.1 p.2) := by
  refine Measurable.of_eval fun k => ?_
  by_cases hk : k ∈ I
  · simp only [mixCopies, hk, ite_true]
    exact (measurable_pi_apply k).comp measurable_fst
  · simp only [mixCopies, hk, ite_false]
    exact (measurable_pi_apply k).comp measurable_snd

theorem mixCopies_measurePreserving {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (I : Finset (Fin N)) :
    Measurable (fun p : Config N × Config N => mixCopies I p.1 p.2) ∧
    MeasurePreserving (fun p : Config N × Config N => mixCopies I p.1 p.2)
      ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => μ)) (Measure.pi fun _ : Fin N => μ) := by
  refine ⟨mixCopies_measurable I, mixCopies_measurable I, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hpre : (fun p : Config N × Config N => mixCopies I p.1 p.2) ⁻¹' (Set.pi univ s) =
      (Set.pi univ fun k => if k ∈ I then s k else univ) ×ˢ (Set.pi univ fun k => if k ∈ I then univ else s k) := by
    ext p
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_prod, mixCopies]
    constructor
    · intro h
      exact ⟨fun k => by
          by_cases hk : k ∈ I
          · simpa [hk] using h k
          · simp [hk], fun k => by
          by_cases hk : k ∈ I
          · simp [hk]
          · simpa [hk] using h k⟩
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k ∈ I
      · simpa [hk] using h1 k
      · simpa [hk] using h2 k
  rw [Measure.map_apply (mixCopies_measurable I) (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : k ∈ I <;> simp [hk]

/-- (VT5-2) Fibre principle. -/
theorem fibre_principle {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (I : Finset (Fin N))
    (E : Set (Config N)) (hE : MeasurableSet E) (ε : ℝ≥0∞)
    (h : ∀ Y : Config N, (Measure.pi fun _ : Fin N => μ) {Z' | mixCopies I Y Z' ∈ E} ≤ ε) :
    (Measure.pi fun _ : Fin N => μ) E ≤ ε := by
  have hMP := (mixCopies_measurePreserving μ I).2
  have hpre : (Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => μ)
      ((fun p : Config N × Config N => mixCopies I p.1 p.2) ⁻¹' E) =
      (Measure.pi fun _ : Fin N => μ) E :=
    hMP.measure_preimage hE.nullMeasurableSet
  rw [← hpre, Measure.prod_apply ((mixCopies_measurable I) hE)]
  calc _ ≤ ∫⁻ _ : Config N, ε ∂(Measure.pi fun _ : Fin N => μ) :=
        lintegral_mono fun Y => h Y
    _ = ε := by simp

end RepulsiveChaos
