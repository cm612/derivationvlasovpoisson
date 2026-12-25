module

public import ChaosF.Section4.FrameDefs
public import ChaosF.Section2.Proofs.ExtNorms
public import ChaosF.Section6.Proofs.CoarseLawTransport
public import ChaosF.Section7.Proofs.ArrWeightedConvolution

/-! # Two-center moment under a transported mark law -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

theorem arr_weighted_law (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ s ∈ Icc 0 T, ∀ u ∈ Icc 0 T, ∀ d : ℝ, 0 < d → ∀ x y : Pos,
      let F := fun z : Phase =>
        (1 / (d + ‖x - (E.φ u s z).1‖)^2) * (1 / (d + ‖y - (E.φ u s z).1‖)^2)
      Integrable F (RepulsiveChaos.markLaw E.f s) ∧
        (∫ z, F z ∂(RepulsiveChaos.markLaw E.f s)) ≤ C / (d + ‖y-x‖) := by
  obtain ⟨A, hA, hconv⟩ := arr_weighted_convolution
  let B := 1 + max 0 (RepulsiveChaos.rhoBound Cf cf)
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos (le_max_left _ _)
  refine ⟨B*A, mul_pos hB hA, ?_⟩
  intro E hE hT s hs u hu d hd x y F
  have hp : 0 < pad := hE.data.toRepulsive.pad_pos
  have htime {t : ℝ} (ht : t ∈ Icc 0 T) : t ∈ paddedWindow E.T pad := by
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hφ, hmap⟩ := coarse_reference_transport hE.data hE.flow (htime hs) (htime hu)
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f s) :=
    (RepulsiveChaos.markLaw_facts hE.data.toRepulsive s (htime hs)).1
  let K := fun z : Pos => (1 / (d + ‖x-z‖)^2) * (1 / (d + ‖y-z‖)^2)
  have hKm : Measurable K := by dsimp [K]; fun_prop
  have hK₀ (z : Pos) : 0 ≤ K z := by dsimp [K]; positivity
  have hKcap (z : Pos) : ‖K z‖ ≤ (1 / d^2) * (1 / d^2) := by
    have hterm (v : Pos) : 1 / (d + ‖v‖)^2 ≤ 1 / d^2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hd.le (le_add_of_nonneg_right (norm_nonneg _)) 2)
    rw [Real.norm_of_nonneg (hK₀ z)]
    exact mul_le_mul (hterm (x-z)) (hterm (y-z)) (by positivity) (by positivity)
  refine ⟨(integrable_const ((1 / d^2) * (1 / d^2))).mono'
    (hKm.comp (measurable_fst.comp hφ.measurable)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => hKcap (E.φ u s z).1), ?_⟩
  let ρ := CoulombCutoff.spatialDensity E.f u
  have hρ₀ (z : Pos) : 0 ≤ ρ z :=
    RepulsiveChaos.spatial_nonneg hE.data.toRepulsive (htime hu) z
  have hρB (z : Pos) : ρ z ≤ B := calc
    ρ z ≤ RepulsiveChaos.rhoBound Cf cf :=
      RepulsiveChaos.spatial_le hE.data.toRepulsive (htime hu) z
    _ ≤ max 0 (RepulsiveChaos.rhoBound Cf cf) := le_max_right _ _
    _ ≤ B := by dsimp [B]; linarith
  have hmarg :
      (∫ z : Phase, K z.1 ∂(RepulsiveChaos.markLaw E.f u)) =
        ∫ z : Pos, ρ z * K z := by
    have hm := xt_marg hE.data (htime hu) (0 : Pos) (g := fun z => K (-z))
      (hKm.comp measurable_neg) (fun z => hKcap (-z))
    simpa only [zero_sub, neg_neg, ρ] using hm
  obtain ⟨hKi, hKv⟩ := hconv d hd x y
  calc
    _ = ∫ z : Phase, K z.1 ∂(RepulsiveChaos.markLaw E.f u) := by
      rw [← hmap]
      exact (integral_map (f := fun z : Phase => K z.1) hφ.measurable.aemeasurable
        (hKm.comp measurable_fst).aestronglyMeasurable).symm
    _ = ∫ z : Pos, ρ z * K z := hmarg
    _ ≤ ∫ z : Pos, B * K z :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => mul_nonneg (hρ₀ z) (hK₀ z))
        (hKi.const_mul B)
        (Filter.Eventually.of_forall fun z => mul_le_mul_of_nonneg_right (hρB z) (hK₀ z))
    _ ≤ _ := by
      rw [integral_const_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hKv hB.le

end ChaosF.Proofs
