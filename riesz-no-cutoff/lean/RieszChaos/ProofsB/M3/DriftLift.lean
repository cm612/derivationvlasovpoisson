module

public import RieszChaos.ProofsB.M3.DriftLiftRows
public import RieszChaos.ProofsB.M3.DriftHyp
public import RieszChaos.ProofsB.Mid.MidResidualM3Data
public import RieszChaos.ProofsB.N2.N2Scales

@[expose] public section

namespace RieszChaos.ProofsB

open RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal

/-- Conditional assembly of the drift field from short-time regularity and jet bounds. -/
theorem mthree_drift_m3_of_pointwise {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc) {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (hα : IsRieszExponent α) (hdα : ∀ z ∈ K, (sc z).d ≤ 2 - α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) (hpoint : mthree_drift_pointwise α T f Φ χ) :
    MidDriftM3Rows (K := K) sc α T f Φ χ := by
  obtain ⟨t₀, ht₀, C, hC, hjet⟩ := hpoint
  obtain ⟨W, hW, _, Q, hQ, hrows⟩ := mthree_drift_rows hf hα hχ hΦ hC
  obtain ⟨Ch, hCh, Hh⟩ := hsc.h_little
  have hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh (lt_min ht₀ hW)
  intro η hη
  refine ⟨Q, hQ, ?_⟩
  filter_upwards [hsc.positive_lengths, hsc.r_le_h, Hh, hsmall, eventually_ge_atTop (1 : ℕ)]
    with N hp hrh hh hsmall' hN z hz s hs
  let a := sc z
  have hr : 0 < a.r N := (hp z hz).1
  have hhpos : 0 < a.h N := (hp z hz).2.1
  have hh' : a.h N ≤ min t₀ W := by
    exact (by simpa only [mul_one] using hh z hz : a.h N ≤ Ch * (N : ℝ) ^ (-hsc.delta)).trans hsmall'
  obtain ⟨hpd, hpm, hgm, hgc, hDm, hB, hg, hD⟩ :=
    hjet (a.r N) (a.h N) s hr (hrh z hz) (hh'.trans (min_le_left _ _)) hs
  refine ⟨hpd, hpm, hgm, hgc, hDm, hB, ?_⟩
  let p := micTriDrift T (a.h N) (shellSymmetrisedKernel α χ (a.r N) f) Φ s
  let g (i j : Phase) := fderiv ℝ (fun v : Pos => p (i.1, v) j) i.2
  let D (i j : Phase) := fderiv ℝ (fun v : Pos => g (i.1, v) j) i.2
  exact mthree_drift_rows_lift (G := fun i j => ‖g i j‖) (D := fun i j => ‖D i j‖)
    (E := mthree_drift_envelope α C (a.r N) (a.h N) Φ s) (a := a) (μ := vlasovMeasure f s)
    hgm.norm hDm.norm (fun i j => norm_nonneg (g i j)) (fun i j => norm_nonneg (D i j)) hQ hη.le hN hr hhpos hg
    (fun i j => (hD i j).trans (mthree_drift_second_le hC hr (hrh z hz) Φ i j))
    (hrows a.d (hsc.d_nonneg z hz) (hdα z hz) (a.r N) (a.h N) s hr (hrh z hz)
      (hh'.trans (min_le_right _ _)) hs)

end RieszChaos.ProofsB
