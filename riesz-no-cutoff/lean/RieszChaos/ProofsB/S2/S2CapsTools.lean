module

public import RieszChaos.ProofsB.S2.S2ODE
public import RieszChaos.ProofsB.S2.S2Radial
public import RieszChaos.ProofsB.S2.S2Scale
public import RieszChaos.ProofsB.S2.S2Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

/-- When the relative speed is bounded below by `U/2`, the time spent by the
relative position in a ball of radius `ρ` is at most `9 ρ / min 1 (U/2)`. -/
lemma s2_case1_ball_measure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {X V A : ℝ → E} {h L U ρ : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hL : 0 ≤ L)
    (hLh : L * h ≤ 1 / 8) (hLh2 : L * h ^ 2 ≤ 1 / 8)
    (hρ : 0 ≤ ρ) (hU : 0 < U)
    (hX : ∀ u ∈ Set.Icc (0 : ℝ) h, HasDerivWithinAt X (V u) (Set.Icc 0 h) u)
    (hV : ∀ u ∈ Set.Icc (0 : ℝ) h, HasDerivWithinAt V (A u) (Set.Icc 0 h) u)
    (hA : ∀ u ∈ Set.Icc (0 : ℝ) h, ‖A u‖ ≤ L * ‖X u‖)
    (hspeed : ∀ u ∈ Set.Icc (0 : ℝ) h, (1 / 2 : ℝ) * U ≤ ‖V u‖) :
    (volume : Measure ℝ).real
        (Set.Icc (0 : ℝ) h ∩ {u : ℝ | ‖X u‖ ≤ ρ})
      ≤ 9 * ρ / min 1 (U / 2) := by
  let v0 : ℝ := min 1 (U / 2)
  have hv0pos : 0 < v0 := lt_min zero_lt_one (by linarith)
  let g : ℝ → ℝ := fun u =>
    if ‖X u‖ ≤ ρ then min 1 (‖V u‖) else 0
  let S : Set ℝ := Set.Icc (0 : ℝ) h ∩ {u : ℝ | ‖X u‖ ≤ ρ}
  have hXc : ContinuousOn X (Set.Icc (0 : ℝ) h) :=
    fun u hu => (hX u hu).continuousWithinAt
  have hVc : ContinuousOn V (Set.Icc (0 : ℝ) h) :=
    fun u hu => (hV u hu).continuousWithinAt
  have hSclosed : IsClosed S := by
    have h := ContinuousOn.preimage_isClosed_of_isClosed hXc isClosed_Icc
      (Metric.isClosed_closedBall (x := (0 : E)) (ε := ρ))
    convert h using 1
    ext u
    simp [S, Metric.mem_closedBall]
  have hSmeas : MeasurableSet S := hSclosed.measurableSet
  -- the visit-curve lemma
  have hvisit := s2_relative_visit_curve_bound (E := E) (X := X) (V := V) (A := A)
    (τ := h) (L := L) (ρ := ρ) (r := 0)
    hh hh1 hL hLh hLh2 hρ le_rfl hX hV hA
  have hvisit' : ∫ u in Set.Icc (0 : ℝ) h, g u ≤ 9 * ρ := by
    simpa [g] using hvisit
  -- integrability of `g` on `Icc 0 h`
  have hXmeas : AEStronglyMeasurable X ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) h)) :=
    hXc.aestronglyMeasurable measurableSet_Icc
  have hVmeas : AEStronglyMeasurable V ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) h)) :=
    hVc.aestronglyMeasurable measurableSet_Icc
  have hVnorm_meas : AEMeasurable (fun u : ℝ => ‖V u‖)
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) h)) :=
    hVmeas.aemeasurable.norm
  have hmin_meas : AEMeasurable (fun u : ℝ => min (1 : ℝ) ‖V u‖)
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) h)) :=
    (aemeasurable_const.min hVnorm_meas)
  have hg_ae_eq : g =ᵐ[(volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) h)]
      S.indicator (fun u => min (1 : ℝ) ‖V u‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    dsimp only [g]
    by_cases hc : ‖X u‖ ≤ ρ
    · have hmem : u ∈ S := ⟨hu, hc⟩
      rw [Set.indicator_of_mem hmem, if_pos hc]
    · have hmem : u ∉ S := fun h => hc h.2
      rw [Set.indicator_of_notMem hmem, if_neg hc]
  have hg_meas : AEStronglyMeasurable g ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) h)) :=
    (hmin_meas.indicator hSmeas).aestronglyMeasurable.congr hg_ae_eq.symm
  have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) h) (volume : Measure ℝ) := by
    have hIcc_fin : (volume : Measure ℝ) (Set.Icc (0 : ℝ) h) < ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    refine MeasureTheory.IntegrableOn.of_bound hIcc_fin hg_meas 1 ?_
    refine Filter.Eventually.of_forall fun u => ?_
    dsimp [g]
    split_ifs
    · have h0 : 0 ≤ min (1 : ℝ) ‖V u‖ := le_min zero_le_one (norm_nonneg (V u))
      have h1 : min (1 : ℝ) ‖V u‖ ≤ 1 := min_le_left _ _
      exact abs_le.mpr ⟨by linarith, h1⟩
    · simp
  let v0 : ℝ := min 1 (U / 2)
  have hv0pos : 0 < v0 := lt_min zero_lt_one (by linarith)
  have hlow : ∫ u in Set.Icc (0 : ℝ) h, v0 * S.indicator (fun _ : ℝ => (1 : ℝ)) u
      ≤ ∫ u in Set.Icc (0 : ℝ) h, g u := by
    have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) h,
        v0 * S.indicator (fun _ : ℝ => (1 : ℝ)) u ≤ g u := by
      intro u hu
      by_cases hc : ‖X u‖ ≤ ρ
      · have hmem : u ∈ S := ⟨hu, hc⟩
        rw [Set.indicator_of_mem hmem]
        have hmin : v0 ≤ min (1 : ℝ) ‖V u‖ := by
          refine min_le_min le_rfl ?_
          have hsp := hspeed u hu
          linarith
        dsimp only [g]
        rw [if_pos hc]
        simpa using hmin
      · have hmem : u ∉ S := fun h => hc h.2
        rw [Set.indicator_of_notMem hmem]
        simp [g, hc]
    have hIntRhs : IntegrableOn g (Set.Icc (0 : ℝ) h) (volume : Measure ℝ) := hg_int
    have hIntLhs : IntegrableOn (fun u : ℝ =>
        v0 * S.indicator (fun _ : ℝ => (1 : ℝ)) u) (Set.Icc (0 : ℝ) h) (volume : Measure ℝ) := by
      have hmeas : AEStronglyMeasurable (fun u : ℝ =>
          v0 * S.indicator (fun _ : ℝ => (1 : ℝ)) u)
          ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) h)) :=
        (((aemeasurable_const (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) h))
            (b := (1 : ℝ))).indicator hSmeas).const_mul v0).aestronglyMeasurable
      have hIcc_fin : (volume : Measure ℝ) (Set.Icc (0 : ℝ) h) < ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      refine MeasureTheory.IntegrableOn.of_bound hIcc_fin hmeas v0 ?_
      refine Filter.Eventually.of_forall fun u => ?_
      by_cases hu : u ∈ S
      · rw [Set.indicator_of_mem hu]
        have : 0 ≤ v0 := hv0pos.le
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hv0pos.le,
          Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
        simpa using hv0pos.le
      · rw [Set.indicator_of_notMem hu, mul_zero, norm_zero]
        exact hv0pos.le
    refine setIntegral_mono_on hIntLhs hIntRhs measurableSet_Icc hpoint
  have hvol_eq : ∫ u in Set.Icc (0 : ℝ) h, v0 * S.indicator (fun _ : ℝ => (1 : ℝ)) u
        ∂(volume : Measure ℝ) = v0 * (volume : Measure ℝ).real S := by
    rw [integral_const_mul]
    rw [setIntegral_indicator hSmeas]
    have hInter : Set.Icc (0 : ℝ) h ∩ S = S := by
      ext u; simp only [Set.mem_inter_iff, S]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h.1, h⟩
    rw [hInter, setIntegral_const, smul_eq_mul, mul_one]
  have hmain : v0 * (volume : Measure ℝ).real S ≤ 9 * ρ := by
    calc v0 * (volume : Measure ℝ).real S
        = ∫ u in Set.Icc (0 : ℝ) h, v0 * S.indicator (fun _ : ℝ => (1 : ℝ)) u
            ∂(volume : Measure ℝ) := hvol_eq.symm
      _ ≤ ∫ u in Set.Icc (0 : ℝ) h, g u ∂(volume : Measure ℝ) := hlow
      _ ≤ 9 * ρ := hvisit'
  rw [le_div_iff₀ hv0pos]
  linarith

end RieszChaos
