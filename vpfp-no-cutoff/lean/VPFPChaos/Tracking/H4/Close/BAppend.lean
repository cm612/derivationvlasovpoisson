module

public import VPFPChaos.Tracking.Interface.H4

/-!
# Splitting `Fin (k+m) → Phase` as a product, measure-preservingly

`Fin.append` identifies `(Fin k → Phase) × (Fin m → Phase)` with `Fin (k+m) → Phase`, and it
carries the product of the Lebesgue measures to the Lebesgue measure. This is the change of
variables used to pass from the density of the level-`(k+m)` marginal to the integral over the
first `k` and the last `m` labels.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `Fin.append` is measurable as a function of the pair. -/
theorem trkH4b_append_measurable (k m : ℕ) :
    Measurable (fun p : (Fin k → Phase) × (Fin m → Phase) => Fin.append p.1 p.2) := by
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact (measurable_pi_apply j).comp measurable_fst
  · simp only [Fin.append_right]
    exact (measurable_pi_apply j).comp measurable_snd

/-- `Fin.append` carries the product Lebesgue measure to the Lebesgue measure. -/
theorem trkH4b_measurePreserving_append (k m : ℕ) :
    MeasurePreserving (fun p : (Fin k → Phase) × (Fin m → Phase) => Fin.append p.1 p.2)
      ((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin m → Phase)))
      (volume : Measure (Fin (k + m) → Phase)) := by
  refine ⟨trkH4b_append_measurable k m, ?_⟩
  have : SigmaFinite (volume : Measure Phase) := inferInstance
  have : SigmaFinite (volume : Measure (Fin k → Phase)) := by
    rw [volume_pi]; infer_instance
  have : SigmaFinite (volume : Measure (Fin m → Phase)) := by
    rw [volume_pi]; infer_instance
  have : SigmaFinite (volume : Measure (Fin (k + m) → Phase)) := by
    rw [volume_pi]; infer_instance
  have hvol : (volume : Measure (Fin (k + m) → Phase)) =
      Measure.pi (fun _ : Fin (k + m) => (volume : Measure Phase)) := volume_pi
  rw [hvol]
  refine (Measure.pi_eq (μ := fun _ : Fin (k + m) => (volume : Measure Phase))
    (μ' := Measure.map (fun p : (Fin k → Phase) × (Fin m → Phase) => Fin.append p.1 p.2)
      ((volume : Measure (Fin k → Phase)).prod (volume : Measure (Fin m → Phase)))) ?_).symm
  intro s hs
  rw [Measure.map_apply (trkH4b_append_measurable k m) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin k → Phase) × (Fin m → Phase) => Fin.append p.1 p.2) ⁻¹'
      (Set.univ.pi s) =
      (Set.univ.pi fun i : Fin k => s (Fin.castAdd m i)) ×ˢ
        (Set.univ.pi fun i : Fin m => s (Fin.natAdd k i)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      exact ⟨fun i => by simpa [Fin.append_left] using h (Fin.castAdd m i),
        fun i => by simpa [Fin.append_right] using h (Fin.natAdd k i)⟩
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa [Fin.append_left] using h1 j
      · simpa [Fin.append_right] using h2 j
  rw [hpre, Measure.prod_prod, volume_pi, volume_pi, Measure.pi_pi, Measure.pi_pi,
    ← Fin.prod_univ_add (fun i : Fin (k + m) => (volume : Measure Phase) (s i))]

end VPFPChaos.Tracking.H4.Close
