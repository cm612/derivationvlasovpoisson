module

public import VPFPChaos.Tracking.H2.Close.DynTimeSum

/-!
# H2 closing, step A4: one-step and telescoping inequality

The surviving mass `Fψ u ψ` with frozen test `ψ`, its integrability, the FTC identity for the gated
increment `Fψ y (Ψ y) - Fψ y (Ψ x)`, and the one-step inequality obtained from the autonomous
signed surviving inequality `trkH2c_surv_signed`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open VPFPChaos.Dynkin CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

variable {U : Type*} [MeasurableSpace U] {N : ℕ}

/-- The gated surviving mass at time `u` with a frozen test `ψ`. -/
noncomputable def trkH2c_Fψ {k : ℕ} (ζ : Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Fin k → Phase)
    (A : ℝ≥0 → Samp U N → ℝ) (u : ℝ≥0) (ψ : (Fin k → Phase) → ℝ) (p : Samp U N) : ℝ :=
  if (u : ℝ≥0∞) < ζ p then Real.exp (-A u p) * ψ (Z u p) else 0

/-- Measurability and integrability of the gated surviving mass. -/
theorem trkH2c_Fψ_integrable {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U}
    [IsProbabilityMeasure ν] {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {ζ : Samp U N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp U N → Fin k → Phase} {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ}
    (hS : StoppedSys hk σ ν W ζ Z b C M)
    {Cc : ℝ} (hCc : 0 ≤ Cc) {c : ℝ≥0 → Samp U N → ℝ} (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ), if live (ζ p) u then c u.toNNReal p
      else 0)
    (hAad : ∀ t, Measurable[filt (U := U) (N := N) t] (A t))
    {ψ : (Fin k → Phase) → ℝ} {K : ℝ} (hψ : IsC3b ψ K) (u : ℝ≥0) :
    Integrable (fun p => trkH2c_Fψ ζ Z A u ψ p) (Pr ν W) := by
  haveI := hW.isProbabilityMeasure
  have hmeas : Measurable fun p : Samp U N => trkH2c_Fψ ζ Z A u ψ p := by
    have hset : MeasurableSet {p : Samp U N | (u : ℝ≥0∞) < ζ p} :=
      measurableSet_lt measurable_const (measurable_stopTime' hS.stop)
    have hY : Measurable fun p : Samp U N => Real.exp (-A u p) * ψ (Z u p) :=
      (Real.continuous_exp.measurable.comp ((hAad u).mono (filt_le u) le_rfl).neg).mul
        (hψ.contDiff.continuous.measurable.comp ((hS.adapted u).mono (filt_le u) le_rfl))
    unfold trkH2c_Fψ
    exact Measurable.ite hset hY measurable_const
  refine integrable_of_abs_le hmeas (c := Real.exp (Cc * u) * K) fun p => ?_
  have hK : 0 ≤ K := (abs_nonneg _).trans (hψ.bound0 0)
  unfold trkH2c_Fψ
  split_ifs
  · rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have hE : Real.exp (-A u p) ≤ Real.exp (Cc * u) := by
      apply Real.exp_le_exp.2
      have h1 := abs_le.1 (trkH2c_abs_A_le hcb hAdef u p)
      linarith [h1.1]
    exact mul_le_mul hE (hψ.bound0 _) (abs_nonneg _) (Real.exp_pos _).le
  · simp only [abs_zero]
    exact mul_nonneg (Real.exp_pos _).le hK

/-- FTC identity for the gated increment of the surviving mass, as an integral over the cell. -/
theorem trkH2c_gated_increment {k : ℕ} (ζ : Samp U N → ℝ≥0∞) (Z : ℝ≥0 → Samp U N → Fin k → Phase)
    (A : ℝ≥0 → Samp U N → ℝ) {t : ℝ≥0} {Ψ Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ}
    (hFTC : ∀ u v z, u ≤ v → v ≤ t → Ψ v z - Ψ u z = ∫ q in (u : ℝ)..(v : ℝ), Ψ' q.toNNReal z)
    {x y : ℝ≥0} (hxy : x ≤ y) (hyt : y ≤ t) (p : Samp U N) :
    trkH2c_Fψ ζ Z A y (Ψ y) p - trkH2c_Fψ ζ Z A y (Ψ x) p
      = ∫ q in (x : ℝ)..(y : ℝ), trkH2c_cellK t Ψ' ζ Z A y q p := by
  unfold trkH2c_Fψ trkH2c_cellK
  by_cases h : (y : ℝ≥0∞) < ζ p
  · simp only [if_pos h]
    rw [intervalIntegral.integral_const_mul, ← mul_sub, hFTC x y (Z y p) hxy hyt]
    congr 1
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hxy)] at hq
    have hle : q.toNNReal ≤ t := by
      rw [Real.toNNReal_le_iff_le_coe]
      exact hq.2.trans (by exact_mod_cast hyt)
    simp only [trkH2c_clamp]
    rw [min_eq_left hle]
  · simp only [if_neg h, sub_zero, zero_sub]
    simp

/-- One mesh step: the gated surviving mass at `y` is bounded by the mass at `x` plus the generator
cell integral (with test frozen at `x`) plus the derivative cell integral. -/
theorem trkH2c_tele_step {k : ℕ} {hk : k ≤ N} {σ : ℝ} {ν : Measure U} [IsProbabilityMeasure ν]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {ζ : Samp U N → ℝ≥0∞} {Z : ℝ≥0 → Samp U N → Fin k → Phase}
    {b : ℝ≥0 → Samp U N → Fin k → Pos} {C M : ℝ} (hS : StoppedSys hk σ ν W ζ Z b C M)
    (hσ : 0 ≤ σ) {Cc : ℝ} (hCc : 0 ≤ Cc) {c : ℝ≥0 → Samp U N → ℝ}
    (hcm : Measurable fun q : ℝ≥0 × Samp U N => c q.1 q.2) (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp U N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p = ∫ u in (0 : ℝ)..(t : ℝ), if live (ζ p) u then c u.toNNReal p
      else 0)
    (hAad : ∀ t, Measurable[filt (U := U) (N := N) t] (A t))
    {Ψ Ψ' : ℝ≥0 → (Fin k → Phase) → ℝ} {K L : ℝ} {t : ℝ≥0}
    (hΨK : ∀ u, u ≤ t → IsC3b (Ψ u) K) (hΨ0 : ∀ u z, u ≤ t → 0 ≤ Ψ u z)
    (hFTC : ∀ u v z, u ≤ v → v ≤ t → Ψ v z - Ψ u z = ∫ q in (u : ℝ)..(v : ℝ), Ψ' q.toNNReal z)
    {x y : ℝ≥0} (hxy : x ≤ y) (hyt : y ≤ t) :
    ∫ p, trkH2c_Fψ ζ Z A y (Ψ y) p ∂(Pr ν W)
      ≤ ∫ p, trkH2c_Fψ ζ Z A x (Ψ x) p ∂(Pr ν W)
        + (∫ p, (∫ q in (x : ℝ)..(y : ℝ), trkH2c_cellG σ (Ψ x) ζ Z b c A q p) ∂(Pr ν W))
        + ∫ p, (∫ q in (x : ℝ)..(y : ℝ), trkH2c_cellK t Ψ' ζ Z A y q p) ∂(Pr ν W) := by
  haveI := hW.isProbabilityMeasure
  have hxt : x ≤ t := hxy.trans hyt
  have hA0 := trkH2c_surv_signed hW hS hσ (hΨK x hxt) (fun z => hΨ0 x z hxt) hCc hcm hcb
    hAdef hAad hxy
  have hA0' : ∫ p, trkH2c_Fψ ζ Z A y (Ψ x) p ∂(Pr ν W)
      ≤ ∫ p, trkH2c_Fψ ζ Z A x (Ψ x) p ∂(Pr ν W)
        + (∫ p, (∫ q in (x : ℝ)..(y : ℝ), trkH2c_cellG σ (Ψ x) ζ Z b c A q p) ∂(Pr ν W)) := hA0
  have hsub := MeasureTheory.integral_sub
    (trkH2c_Fψ_integrable hW hS hCc hcb hAdef hAad (hΨK y hyt) y)
    (trkH2c_Fψ_integrable hW hS hCc hcb hAdef hAad (hΨK x hxt) y)
  have hD : ∫ p, (trkH2c_Fψ ζ Z A y (Ψ y) p - trkH2c_Fψ ζ Z A y (Ψ x) p) ∂(Pr ν W)
      = ∫ p, (∫ q in (x : ℝ)..(y : ℝ), trkH2c_cellK t Ψ' ζ Z A y q p) ∂(Pr ν W) := by
    congr 1
    funext p
    exact trkH2c_gated_increment ζ Z A hFTC hxy hyt p
  have hsub' : ∫ p, trkH2c_Fψ ζ Z A y (Ψ y) p ∂(Pr ν W)
      = ∫ p, trkH2c_Fψ ζ Z A y (Ψ x) p ∂(Pr ν W)
        + ∫ p, (trkH2c_Fψ ζ Z A y (Ψ y) p - trkH2c_Fψ ζ Z A y (Ψ x) p) ∂(Pr ν W) := by
    rw [hsub]
    ring
  rw [hsub', hD]
  linarith [hA0']

/-- Telescoping of a sequence satisfying a one-step inequality. -/
theorem trkH2c_telescope (P X Y : ℕ → ℝ) :
    ∀ n : ℕ, (∀ j < n, P (j + 1) ≤ P j + X j + Y j) →
      P n ≤ P 0 + ∑ j ∈ Finset.range n, X j + ∑ j ∈ Finset.range n, Y j
  | 0, _ => by simp
  | n + 1, h => by
    have ih := trkH2c_telescope P X Y n (fun j hj => h j (by omega))
    have hn := h n (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

end VPFPChaos.Tracking.H2.Close
