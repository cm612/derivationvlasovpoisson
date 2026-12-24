module

public import ChaosF.Section7.Proofs.SignedOffsets

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set S6
open scoped ENNReal

theorem unit_offsets_measurable (N : ℕ) :
    MeasurableSet {ξ : Fin N → Pos | ∀ i, ‖ξ i‖ ≤ 1} := by
  have heq : {ξ : Fin N → Pos | ∀ i, ‖ξ i‖ ≤ 1} =
      ⋂ i : Fin N, {ξ : Fin N → Pos | ‖ξ i‖ ≤ 1} := by ext ξ; simp
  rw [heq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (continuous_norm.measurable.comp (measurable_pi_apply i)) measurable_const

/-- Convert a bound uniform in the unused offsets into an exceptional
probability bound on the full array of offsets. -/
theorem signed_lift_tail {N n : ℕ} (F : Pred) (L : Restart N) (χ : ℝ → ℝ)
    (Z : Config N) (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (b : ℝ) (δ : ℝ≥0∞)
    (hProb : ∀ i, IsProbabilityMeasure (F.offLaw N L.I.a (Z i)))
    (hSupp : ∀ i, F.offLaw N L.I.a (Z i) {x | 1 < ‖x‖} = 0)
    (hMeas : ∀ e, Measurable (fun ξ : Fin N → Pos =>
      incr F L χ Z (shift Z ξ) (M e).1 (M e).2))
    (hTail : ∀ ξ : Fin N → Pos, (Measure.pi (F.pairLaw L.I.a Z M))
      {ω | b < |∑ e, Xinc F L χ Z M ξ {e} ω e|} ≤ δ) :
    (Measure.pi fun i => F.offLaw N L.I.a (Z i))
      {ξ | b < |∑ e, incr F L χ Z (shift Z ξ) (M e).1 (M e).2|} ≤ δ := by
  classical
  let μ := fun i => F.offLaw N L.I.a (Z i)
  let U : Set (Fin N → Pos) := {ξ | ∀ i, ‖ξ i‖ ≤ 1}
  let B : Set (Fin N → Pos) :=
    {ξ | b < |∑ e, incr F L χ Z (shift Z ξ) (M e).1 (M e).2|}
  have hU : ∀ᵐ ξ ∂(Measure.pi μ), ξ ∈ U := offset_unit_ball_ae F L.I.a Z hSupp
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun e _ => hMeas e))
  have heq : Measure.pi μ B = Measure.pi μ (B ∩ U) := by
    apply measure_congr
    filter_upwards [hU] with ξ hξ
    simp [hξ]
  change Measure.pi μ B ≤ δ
  rw [heq]
  let f : Fin n ⊕ Fin n ↪ Fin N := ⟨_,hM⟩
  have hf (e : Fin n) : f (.inl e) = (M e).1 ∧ f (.inr e) = (M e).2 := ⟨rfl,rfl⟩
  refine pairSlice_bound f μ (B ∩ U) (hB.inter (unit_offsets_measurable N)) δ ?_
  intro y
  let ξ : Fin N → Pos := fun i => if h : i ∉ range f then y ⟨i,h⟩ else 0
  refine (measure_mono ?_).trans (hTail ξ)
  intro ω hω
  let z := pairSliceEquiv f (ω,y)
  have hz : ∀ i, ‖z i‖ ≤ 1 := hω.2
  have he : glue M ξ ω = z := by
    have hglue := pairSlice_glue M f hf ω y
    change glue M ξ ω = fun i => clip (z i) at hglue
    rw [hglue]
    funext i
    rw [clip,if_pos (hz i)]
  have hω' : b < |∑ e, incr F L χ Z (shift Z z) (M e).1 (M e).2| := hω.1
  simpa only [Set.mem_setOf_eq,Xinc,he,frozen_singleton_eq] using hω'

end ChaosF.S7
