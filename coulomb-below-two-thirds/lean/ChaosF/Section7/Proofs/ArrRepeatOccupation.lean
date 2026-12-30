module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.SignedPhysicalOccupation
public import ChaosF.Section7.Proofs.SignedMixedOccupation
public import ChaosF.Section7.Proofs.ArrRepeatKernel
public import ChaosF.Section6.Proofs.CoarseLawTransport

/-! # The integrated product of two occupation weights -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S7
open scoped ENNReal

theorem arr_repeat_occupation {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad Cf cf f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {s α a b θ : ℝ} (hs : s ∈ paddedWindow T pad)
    (hα : α ≤ a) (hab : a ≤ b) (hb : b ≤ θ) (hw : Icc α θ ⊆ paddedWindow T pad)
    (hsmall : Cf * (θ-α)^2 ≤ 1/4) (x y : Phase) (r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    (∫⁻ z, signedOcc φ s a b x r z * signedOcc φ s α θ y R z ∂RepulsiveChaos.markLaw f s) ≤
      ENNReal.ofReal ((b-a)*8*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)*
        (min r R)^3*max r R) := by
  let μ := RepulsiveChaos.markLaw f s
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData s hs).1
  let cl (t : ℝ) := max a (min t b)
  let cr (u : ℝ) := max α (min u θ)
  let A (z : Phase) (t : ℝ) := if ‖(φ (cl t) s z).1-(φ (cl t) s x).1‖ ≤ r then (1 : ℝ≥0∞) else 0
  let B (z : Phase) (u : ℝ) := if ‖(φ (cr u) s z).1-(φ (cr u) s y).1‖ ≤ R then (1 : ℝ≥0∞) else 0
  have hsub : Icc a b ⊆ Icc α θ := Icc_subset_Icc hα hb
  have hθ : α ≤ θ := hα.trans (hab.trans hb)
  have hA : Measurable (Function.uncurry A) := signed_occ_integrand_meas hφ hs hab (hsub.trans hw) x r
  have hB : Measurable (Function.uncurry B) := signed_occ_integrand_meas hφ hs hθ hw y R
  have hcl (t : ℝ) (ht : t ∈ Icc a b) : cl t = t := by simp [cl, min_eq_left ht.2, max_eq_right ht.1]
  have hcr (u : ℝ) (hu : u ∈ Icc α θ) : cr u = u := by simp [cr, min_eq_left hu.2, max_eq_right hu.1]
  have hAe (z : Phase) : signedOcc φ s a b x r z = ∫⁻ t in Icc a b, A z t := by
    unfold signedOcc
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [A, hcl t ht]
  have hBe (z : Phase) : signedOcc φ s α θ y R z = ∫⁻ u in Icc α θ, B z u := by
    unfold signedOcc
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simp only [B, hcr u hu]
  simp_rw [hAe, hBe]
  rw [signed_mixed_occupation μ (volume.restrict (Icc a b)) (volume.restrict (Icc α θ)) A B hA hB]
  refine le_trans ?_ (arr_repeat_kernel hf hφ hs hα hab hb hw hsmall x y r R hr hR)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  let Q : Set Phase :=
    {z | ‖(φ t s z).1-(φ t s x).1‖ ≤ r ∧ ‖(φ u s z).1-(φ u s y).1‖ ≤ R}
  have hQt := (coarse_reference_transport hf hφ hs (hw (hsub ht))).1.fst
  have hQu := (coarse_reference_transport hf hφ hs (hw hu)).1.fst
  have hQ : MeasurableSet Q :=
    (measurableSet_le (hQt.sub continuous_const).norm.measurable measurable_const).inter
      (measurableSet_le (hQu.sub continuous_const).norm.measurable measurable_const)
  have hEq : (fun z => A z t * B z u) = Q.indicator (1 : Phase → ℝ≥0∞) := by
    funext z
    simp only [A, B, hcl t ht, hcr u hu, Q, indicator, mem_setOf_eq, Pi.one_apply]
    split_ifs <;> simp_all
  rw [hEq, lintegral_indicator_one hQ]

end ChaosF.Proofs
