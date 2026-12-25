module

public import ChaosF.Section6.Proofs.CoarseLawTransport

/-! # Part F, Section 4: one mesh point of the pair bound (P1, helper)

For a reference flow `φ`, the mass of the product ball `closedBall x₀ ρ₁ ×ˢ closedBall v₀ ρ₂`
at time `s`, pulled back to time `t` by `φ s t`, is at most `C · (ρ₁³) · (ρ₂³)`:
the transport lemma moves the law at time `t` to the law at time `s`, which has density at most `C`. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory
open scoped ENNReal

/-- The volume of a closed ball of radius `ρ ≥ 0` in `Pos` (dimension three). -/
lemma prc_ball_volume (x : Pos) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume (Metric.closedBall x ρ) =
      ENNReal.ofReal (ρ ^ 3) * volume (Metric.closedBall (0 : Pos) 1) := by
  rw [Measure.addHaar_closedBall volume x hρ]
  simp

/-- The density of `f t` is bounded by `C` on the padded window. -/
lemma prc_density_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) : f t z ≤ C := by
  have h := hf.density_derivatives t ht z 0 (Nat.zero_le _)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hf.positive t ht z)] at h
  have hexp : Real.exp (-c * (‖z.1‖ + ‖z.2‖)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := hf.c_pos
    have := norm_nonneg z.1
    have := norm_nonneg z.2
    nlinarith
  have hC := hf.C_pos
  nlinarith

/-- Transport of the reference law: the pull-back of a set by `φ s t` has the law at time `s`. -/
lemma prc_markLaw_pre {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {s t : ℝ}
    (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) {A : Set Phase}
    (hA : MeasurableSet A) :
    RepulsiveChaos.markLaw f t (φ s t ⁻¹' A) = RepulsiveChaos.markLaw f s A := by
  obtain ⟨hcont, hmap⟩ := coarse_reference_transport hf hφ ht hs
  calc RepulsiveChaos.markLaw f t (φ s t ⁻¹' A)
      = ((RepulsiveChaos.markLaw f t).map (φ s t)) A :=
        (Measure.map_apply hcont.measurable hA).symm
    _ = RepulsiveChaos.markLaw f s A := by rw [hmap]

/-- Mass of a product ball at time `s`, measured at time `t` through `φ s t`. -/
lemma prc_ball_pair_mass {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {s t : ℝ}
    (hs : s ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) (x₀ v₀ : Pos)
    {ρ₁ ρ₂ : ℝ} (h1 : 0 ≤ ρ₁) (h2 : 0 ≤ ρ₂) :
    RepulsiveChaos.markLaw f t {z | ‖x₀ - (φ s t z).1‖ ≤ ρ₁ ∧ ‖v₀ - (φ s t z).2‖ ≤ ρ₂} ≤
      ENNReal.ofReal Cf * (ENNReal.ofReal (ρ₁ ^ 3) * volume (Metric.closedBall (0 : Pos) 1)) *
        (ENNReal.ofReal (ρ₂ ^ 3) * volume (Metric.closedBall (0 : Pos) 1)) := by
  have hA : MeasurableSet (Metric.closedBall x₀ ρ₁ ×ˢ Metric.closedBall v₀ ρ₂) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have hset : {z : Phase | ‖x₀ - (φ s t z).1‖ ≤ ρ₁ ∧ ‖v₀ - (φ s t z).2‖ ≤ ρ₂} =
      φ s t ⁻¹' (Metric.closedBall x₀ ρ₁ ×ˢ Metric.closedBall v₀ ρ₂) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_prod, Metric.mem_closedBall,
      dist_eq_norm, norm_sub_rev x₀, norm_sub_rev v₀]
  rw [hset, prc_markLaw_pre hf hφ hs ht hA]
  unfold RepulsiveChaos.markLaw CoulombCutoff.initialMeasure
  rw [withDensity_apply _ hA]
  calc ∫⁻ z in Metric.closedBall x₀ ρ₁ ×ˢ Metric.closedBall v₀ ρ₂, ENNReal.ofReal (f s z)
      ≤ ∫⁻ _ in Metric.closedBall x₀ ρ₁ ×ˢ Metric.closedBall v₀ ρ₂, ENNReal.ofReal Cf :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (prc_density_le hf hs z)
    _ = ENNReal.ofReal Cf * volume (Metric.closedBall x₀ ρ₁ ×ˢ Metric.closedBall v₀ ρ₂) :=
        setLIntegral_const _ _
    _ = ENNReal.ofReal Cf * (volume (Metric.closedBall x₀ ρ₁) * volume (Metric.closedBall v₀ ρ₂)) := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ = _ := by
        rw [prc_ball_volume x₀ h1, prc_ball_volume v₀ h2]
        ring

end ChaosF.Proofs
