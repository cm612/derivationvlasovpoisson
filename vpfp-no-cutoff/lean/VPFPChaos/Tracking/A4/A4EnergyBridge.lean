module

public import VPFPChaos.Tracking.A4.A4Residuals
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# A4 support: bridge for the weighted energy input

`trkA4_EnergyL2Input` states the inner weighted `L²` slice as
`∫ |G|² w` via the product `ENNReal.ofReal w * ENNReal.ofReal (|G|²)` (the shape
used by `trkA4_g2_interp_of_sup`).  This file records the equivalent
`ENNReal.ofReal (|G|² * w)` joint-measurability/energy formulation and proves that
it discharges `trkA4_EnergyL2Input` by Tonelli measurability.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The A4 weight is nonnegative. -/
lemma trkA4_w_nonneg (m lam : ℝ) (z : Phase) : 0 ≤ trkA4_w m lam z := by
  unfold trkA4_w
  have h1 : 0 ≤ (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) :=
    Real.rpow_nonneg (by positivity) _
  exact mul_nonneg h1 (Real.exp_pos _).le

/-- TeX-shaped weighted energy input: joint AEMeasurability of
`(s,z) ↦ ofReal(|G(s,z)|² w(z))` on `(0,t] × R⁶` and the bound
`ν ∫₀ᵗ ∫ |G|² w ≤ C a⁻¹`. -/
def trkA4_EnergyL2InputTeX : Prop :=
  ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
  ∀ (φ : Pos → ℝ), trkA4_Mollifier φ →
  ∀ (lam : ℝ), 0 < lam → lam ≤ κ / 2 → lam ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (ν : ℝ), 0 < ν → ν ≤ 1 →
      ∀ (E : ℝ → Pos → Pos),
        Measurable (fun p : ℝ × Pos => E p.1 p.2) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀) →
        (∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖) →
      ∀ (W : Measure C(ℝ≥0, Pos)), IsWienerMeasure W →
      ∀ (N : ℕ), 2 ≤ N →
      ∀ (Φ : ℝ → ℝ → Phase → C(ℝ≥0, Pos) → ℝ → Phase),
        trkA4_Flow ν T E W Φ →
        ∀ (y : Pos) (k : Fin 3) (t : ℝ), 0 ≤ t → t ≤ T →
          AEMeasurable (fun p : ℝ × Phase =>
              ENNReal.ofReal
                (‖trkA4_G φ (trkA4_a N) W Φ p.1 t y k p.2‖ ^ 2 *
                  trkA4_w m lam p.2))
            ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod volume) ∧
          ENNReal.ofReal ν * ∫⁻ s in Set.Ioc (0 : ℝ) t,
              (∫⁻ z : Phase,
                ENNReal.ofReal
                  (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2 *
                    trkA4_w m lam z)) ≤
            ENNReal.ofReal (C * (trkA4_a N)⁻¹)

/-- The TeX-shaped energy input implies `trkA4_EnergyL2Input`. -/
theorem trkA4_EnergyL2Input_of_tex (h : trkA4_EnergyL2InputTeX) :
    trkA4_EnergyL2Input := by
  intro T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  obtain ⟨C, hCpos, hB⟩ := h T C₀ m κ hT hm hκ φ hφ lam hlam hlamκ hlam1
  refine ⟨C, hCpos, ?_⟩
  intro ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT
  obtain ⟨hmeas, henergy⟩ :=
    hB ν hν hν1 E hE_meas hE_bdd hE_lip W hW N hN Φ hΦ y k t ht0 htT
  let f : ℝ × Phase → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (‖trkA4_G φ (trkA4_a N) W Φ p.1 t y k p.2‖ ^ 2 *
      trkA4_w m lam p.2)
  let g : ℝ × Phase → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (trkA4_w m lam p.2) *
      ENNReal.ofReal (‖trkA4_G φ (trkA4_a N) W Φ p.1 t y k p.2‖ ^ 2)
  have hfg : f = g := by
    funext p
    dsimp [f, g]
    rw [mul_comm (ENNReal.ofReal (trkA4_w m lam p.2))]
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  have hmeas_g : AEMeasurable g
      ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod volume) := by
    rw [← hfg]
    exact hmeas
  have hslice : AEMeasurable
      (fun s : ℝ => ∫⁻ z : Phase,
        ENNReal.ofReal (trkA4_w m lam z) *
          ENNReal.ofReal
            (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2))
      (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    AEMeasurable.lintegral_prod_right' hmeas_g
  refine ⟨hslice, ?_⟩
  have hinner : ∀ s : ℝ,
      (∫⁻ z : Phase,
        ENNReal.ofReal (trkA4_w m lam z) *
          ENNReal.ofReal
            (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2)) =
      ∫⁻ z : Phase,
        ENNReal.ofReal
          (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2 *
            trkA4_w m lam z) := by
    intro s
    apply lintegral_congr
    intro z
    rw [mul_comm (ENNReal.ofReal (trkA4_w m lam z))]
    exact (ENNReal.ofReal_mul (sq_nonneg _)).symm
  calc ENNReal.ofReal ν * ∫⁻ s in Set.Ioc (0 : ℝ) t,
        (∫⁻ z : Phase,
          ENNReal.ofReal (trkA4_w m lam z) *
            ENNReal.ofReal
              (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2))
      = ENNReal.ofReal ν * ∫⁻ s in Set.Ioc (0 : ℝ) t,
          (∫⁻ z : Phase,
            ENNReal.ofReal
              (‖trkA4_G φ (trkA4_a N) W Φ s t y k z‖ ^ 2 *
                trkA4_w m lam z)) := by
        congr 1
        apply lintegral_congr
        exact hinner
    _ ≤ ENNReal.ofReal (C * (trkA4_a N)⁻¹) := henergy

end VPFPChaos.Tracking.A4
