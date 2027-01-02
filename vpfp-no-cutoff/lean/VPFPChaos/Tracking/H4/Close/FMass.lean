module

public import VPFPChaos.Tracking.Interface.H4

/-!
# The `k = 0` marginal is its total mass (item B, part 3a)

The space `Fin 0 → Phase` is a point with volume `1`. For a finite measure `μ` on it, the
`k = 0` quantity `Y_0 = (∫ (e^{λ 𝔥_0} h_0)^q 𝒲_0)^{1/q}` with `h_0 = dμ/dvol` equals `μ univ`.
Main declaration: `trkH4f_zero_mass_eq`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open MeasureTheory CoulombCutoff Set
open scoped ENNReal

/-- The one-point space `Fin 0 → Phase` has volume one. -/
theorem trkH4f_volume_fin0_univ : (volume : Measure (Fin 0 → Phase)) univ = 1 := by
  rw [Measure.volume_pi_eq_dirac]
  simp

/-- Every measure on `Fin 0 → Phase` is absolutely continuous for the volume. -/
theorem trkH4f_ac_fin0 (μ : Measure (Fin 0 → Phase)) :
    μ ≪ (volume : Measure (Fin 0 → Phase)) := by
  intro s hs
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, measure_empty]
  · exfalso
    have hsu : s = univ := by
      ext y
      exact ⟨fun _ => mem_univ y, fun _ => by rw [Subsingleton.elim y x]; exact hx⟩
    rw [hsu, trkH4f_volume_fin0_univ] at hs
    exact one_ne_zero hs

/-- **The `k = 0` marginal equals its total mass.** For a finite measure `μ` on the one-point
space, the `k = 0` norm `(∫ (e^{s 𝔥_0} h_0)^q 𝒲_0)^{1/q}` is `(μ univ).toReal`. -/
theorem trkH4f_zero_mass_eq (φ : Pos → ℝ) (N : ℕ) (m : ℝ) (q : ℕ) (hq : 1 ≤ q)
    (μ : Measure (Fin 0 → Phase)) [IsFiniteMeasure μ] (s : ℝ) :
    (∫ z : Fin 0 → Phase,
        (Real.exp (s * VPFPChaos.Tracking.Interface.trkH4_Hk φ N 0 z) *
          ENNReal.toReal (μ.rnDeriv volume z)) ^ q *
          VPFPChaos.Tracking.Interface.trkH4_Wcal m q 0 z) ^ (1 / (q : ℝ))
      = (μ univ).toReal := by
  haveI : IsFiniteMeasure (volume : Measure (Fin 0 → Phase)) :=
    ⟨by rw [trkH4f_volume_fin0_univ]; exact ENNReal.one_lt_top⟩
  have hwd := Measure.withDensity_rnDeriv_eq μ volume (trkH4f_ac_fin0 μ)
  have hall : ∀ a b : Fin 0 → Phase, μ.rnDeriv volume a = μ.rnDeriv volume b :=
    fun a b => by rw [Subsingleton.elim a b]
  have h : (volume.withDensity (μ.rnDeriv volume)) univ = μ univ := by rw [hwd]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_unique,
    trkH4f_volume_fin0_univ, mul_one] at h
  have hrn : ∀ x : Fin 0 → Phase, μ.rnDeriv volume x = μ univ :=
    fun x => (hall x _).trans h
  have hvol : (volume : Measure (Fin 0 → Phase)).real univ = 1 := by
    rw [Measure.real, trkH4f_volume_fin0_univ, ENNReal.toReal_one]
  have hHk : ∀ x : Fin 0 → Phase, Real.exp (s * VPFPChaos.Tracking.Interface.trkH4_Hk φ N 0 x) = 1 := by
    intro x
    simp [VPFPChaos.Tracking.Interface.trkH4_Hk]
  have hW : ∀ x : Fin 0 → Phase, VPFPChaos.Tracking.Interface.trkH4_Wcal m q 0 x = 1 := by
    intro x
    simp [VPFPChaos.Tracking.Interface.trkH4_Wcal]
  rw [integral_unique, hvol, one_smul]
  simp only [hHk, hW, hrn, one_mul, mul_one]
  have hnn : 0 ≤ ENNReal.toReal (μ univ) := ENNReal.toReal_nonneg
  rw [one_div, Real.pow_rpow_inv_natCast hnn (by omega)]

end VPFPChaos.Tracking.H4.Close
