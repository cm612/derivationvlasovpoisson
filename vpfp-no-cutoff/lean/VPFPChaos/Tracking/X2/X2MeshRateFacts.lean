module

public import VPFPChaos.Tracking.X2.X2MeshPathFacts
public import VPFPChaos.Tracking.X2.X2MeshLocalizeGen

/-!
# X2: elementary integral facts for the cutoff rate difference

This module isolates the small amount of integration algebra used to identity
`A n t - A n s` with `lam * int G + nu lam^2 int C` on a window.  Keeping it
separate from the large local setup avoids expensive definitional unfolding.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.Interface CoulombCutoff
  MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- For a jointly measurable bounded coefficient `c`, the path `u ↦ c (u⁺) p` is
measurable in the real time. -/
lemma trkX2_c_toNNReal_measurable {N : ℕ}
    {c : ℝ≥0 → (Config N × Noise N) → ℝ}
    (hc_meas : Measurable fun q : ℝ≥0 × (Config N × Noise N) => c q.1 q.2)
    (p : Config N × Noise N) :
    Measurable fun u : ℝ => c (Real.toNNReal u) p := by
  have hmap : Measurable fun u : ℝ => (Real.toNNReal u, p) :=
    measurable_real_toNNReal.prodMk measurable_const
  exact hc_meas.comp hmap

/-- Difference of the cumulative rate integral on a window, split into the
generator and carré-du-champ integrals. -/
lemma trkX2_adiff_of_pointwise {N : ℕ}
    {ζ : Config N × Noise N → ℝ≥0∞}
    {c : ℝ≥0 → Config N × Noise N → ℝ} {Cc : ℝ}
    (hc_meas : Measurable fun q : ℝ≥0 × (Config N × Noise N) => c q.1 q.2)
    (hc_bound : ∀ u p, |c u p| ≤ Cc)
    (hc_zero : ∀ (u : ℝ≥0) p, ¬ live (ζ p) (u : ℝ) → c u p = 0)
    {A : ℝ≥0 → Config N × Noise N → ℝ}
    (hAdef : ∀ p (r : ℝ≥0), A r p = ∫ u in (0 : ℝ)..(r : ℝ),
      if live (ζ p) u then c u.toNNReal p else 0)
    {sNN tNN : ℝ≥0} (hstNN : sNN ≤ tNN) (p : Config N × Noise N)
    {G C : ℝ → ℝ} (lam ν : ℝ)
    (hpoint : ∀ u ∈ Icc (sNN : ℝ) (tNN : ℝ),
      c (Real.toNNReal u) p = lam * G u + ν * lam ^ 2 * C u)
    (hGcontOn : ContinuousOn G (Icc (sNN : ℝ) (tNN : ℝ)))
    (hCcontOn : ContinuousOn C (Icc (sNN : ℝ) (tNN : ℝ))) :
    A tNN p - A sNN p = lam * (∫ u in (sNN : ℝ)..(tNN : ℝ), G u) +
      ν * lam ^ 2 * (∫ u in (sNN : ℝ)..(tNN : ℝ), C u) := by
  have hstR : (sNN : ℝ) ≤ (tNN : ℝ) := by exact_mod_cast hstNN
  have hFmeas : Measurable fun u : ℝ => c (Real.toNNReal u) p :=
    trkX2_c_toNNReal_measurable hc_meas p
  have hAdef' : ∀ r : ℝ≥0, A r p =
      ∫ u in (0 : ℝ)..(r : ℝ), c (Real.toNNReal u) p := by
    intro r
    rw [hAdef p r]
    refine intervalIntegral.integral_congr fun u hu => ?_
    by_cases hl : live (ζ p) u
    · rw [if_pos hl]
    · rw [if_neg hl]
      have hnot : ¬ live (ζ p) (Real.toNNReal u) := by
        unfold live at hl ⊢
        rwa [Real.toNNReal_coe]
      exact (hc_zero (Real.toNNReal u) p hnot).symm
  have hInt0s : IntervalIntegrable (fun u : ℝ => c (Real.toNNReal u) p)
      volume 0 (sNN : ℝ) :=
    trkX2_intervalIntegrable_of_bound hFmeas
      (fun u => hc_bound (Real.toNNReal u) p) 0 (sNN : ℝ)
  have hIntst : IntervalIntegrable (fun u : ℝ => c (Real.toNNReal u) p)
      volume (sNN : ℝ) (tNN : ℝ) :=
    trkX2_intervalIntegrable_of_bound hFmeas
      (fun u => hc_bound (Real.toNNReal u) p) (sNN : ℝ) (tNN : ℝ)
  have hAdj := intervalIntegral.integral_add_adjacent_intervals hInt0s hIntst
  have hAdiff0 : A tNN p - A sNN p =
      ∫ u in (sNN : ℝ)..(tNN : ℝ), c (Real.toNNReal u) p := by
    rw [hAdef' tNN, hAdef' sNN]
    linarith
  have hIntEq : (∫ u in (sNN : ℝ)..(tNN : ℝ), c (Real.toNNReal u) p) =
      ∫ u in (sNN : ℝ)..(tNN : ℝ), (lam * G u + ν * lam ^ 2 * C u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hstR] at hu
    exact hpoint u hu
  have hGint : IntervalIntegrable G volume (sNN : ℝ) (tNN : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hstR] using hGcontOn
  have hCint : IntervalIntegrable C volume (sNN : ℝ) (tNN : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le hstR] using hCcontOn
  have hsplit : (∫ u in (sNN : ℝ)..(tNN : ℝ), (lam * G u + ν * lam ^ 2 * C u))
      = lam * (∫ u in (sNN : ℝ)..(tNN : ℝ), G u) +
        ν * lam ^ 2 * (∫ u in (sNN : ℝ)..(tNN : ℝ), C u) := by
    have h1 : IntervalIntegrable (fun u : ℝ => lam * G u) volume (sNN : ℝ) (tNN : ℝ) :=
      hGint.const_mul lam
    have h2 : IntervalIntegrable (fun u : ℝ => ν * lam ^ 2 * C u)
        volume (sNN : ℝ) (tNN : ℝ) :=
      hCint.const_mul (ν * lam ^ 2)
    rw [intervalIntegral.integral_add h1 h2]
    rw [intervalIntegral.integral_const_mul lam,
      intervalIntegral.integral_const_mul (ν * lam ^ 2)]
  calc A tNN p - A sNN p
      = ∫ u in (sNN : ℝ)..(tNN : ℝ), c (Real.toNNReal u) p := hAdiff0
    _ = ∫ u in (sNN : ℝ)..(tNN : ℝ), (lam * G u + ν * lam ^ 2 * C u) := hIntEq
    _ = lam * (∫ u in (sNN : ℝ)..(tNN : ℝ), G u) +
        ν * lam ^ 2 * (∫ u in (sNN : ℝ)..(tNN : ℝ), C u) := hsplit

end VPFPChaos.Tracking.X2
