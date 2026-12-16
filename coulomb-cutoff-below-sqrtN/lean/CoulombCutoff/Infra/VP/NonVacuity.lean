module

public import CoulombCutoff.Infra.VP.GlobalExistence
public import CoulombCutoff.Infra.VP.TimeReversal

/-!
# Non-vacuity of the main theorem

Realises "for global existence ... see Grass [Thm 4.2.1], using time reversal for `t < 0`"
(rev4 L277--279; infrastructure I5; node A.I5.5): every short datum has a classical solution on all
of `ℝ` (deviation D1 of PLAN S4), for both signs `ω = ±1`. Assembly: forward solution on `(-δ, ∞)`
(A.I5.3), reversed solution of the reflected datum on `(-∞, δ)` (A.I5.4), glued by uniqueness
(`vp_solution_unique_on`, `exists_vpSolution_on_union`).
-/

@[expose] public section

namespace CoulombCutoff

/-- Non-vacuity (A.I5.5): every short datum is the time-zero value of a classical solution on `ℝ`
for `ω = 1` and for `ω = -1`. -/
theorem exists_vpSolution_of_isShortDatum {ω : ℝ} (hω : ω = 1 ∨ ω = -1) :
    ∀ (c M B : ℝ) (fin : Phase → ℝ), IsShortDatum c M B fin →
      ∃ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f ∧ f 0 = fin := by
  intro c M B fin hfin
  obtain ⟨δ₁, hδ₁, f₁, hf₁, hf₁0⟩ := vp_global_existence_forward hω hfin
  obtain ⟨δ₂, hδ₂, g, hg, hg0⟩ := vp_global_existence_forward hω hfin.reflect
  have hr := hg.timeReverse
  have hpre : ((fun t : ℝ => -t) ⁻¹' Set.Ioi (-δ₂)) = Set.Iio δ₂ := by
    ext t; simp
  rw [hpre] at hr
  have h0 : f₁ 0 = timeReverse g 0 := by
    funext z
    simp only [timeReverse, neg_zero, hg0, hf₁0, neg_neg]
  obtain ⟨f, hf, he1, _⟩ := exists_vpSolution_on_union hω hf₁ hr
    (show (0 : ℝ) ∈ Set.Ioi (-δ₁) by simp [hδ₁]) (show (0 : ℝ) ∈ Set.Iio δ₂ by simp [hδ₂]) h0
  have hu : Set.Ioi (-δ₁) ∪ Set.Iio δ₂ = Set.univ := by
    ext t; simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_univ, iff_true]
    by_contra h; push Not at h; linarith [h.1, h.2]
  rw [hu] at hf
  refine ⟨f, (isClassicalVPSolution_iff_on_univ ω f).2 hf, ?_⟩
  rw [he1 0 (by simp [hδ₁]), hf₁0]

end CoulombCutoff
