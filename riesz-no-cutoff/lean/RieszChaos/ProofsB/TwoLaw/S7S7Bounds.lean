module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S7.S7Bounds
public import RieszChaos.ProofsB.TwoLaw.RieszFlowPotential

/-! Version for two laws of
`RieszChaos.ProofsB.S7.S7Bounds`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S7

open RieszChaos

lemma exists_profile_velocity_majorant_gen {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : GPath α T f) :
    ∃ Cdec : ℝ, 0 ≤ Cdec ∧
      ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
        f t z ≤ Cdec * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := schwartz_value_bound_gen hf
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have hpos : 0 ≤ f t z := hf.nonnegative t ht z
  have hval : f t z ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hpos] using hC t ht z
  have h2 := one_add_phaseNormSq_rpow_neg_four_le z.1 z.2
  have hxle : (1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
    have hxbase : 1 ≤ 1 + ‖z.1‖ ^ 2 := by nlinarith [sq_nonneg ‖z.1‖]
    exact Real.rpow_le_one_of_one_le_of_nonpos hxbase (by norm_num)
  calc f t z ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) := hval
    _ ≤ C * ((1 + ‖z.1‖ ^ 2) ^ (-2 : ℝ) * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 hC0
    _ ≤ C * (1 * (1 + ‖z.2‖ ^ 2) ^ (-2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        exact mul_le_mul_of_nonneg_right hxle (by positivity)
    _ = C * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ) := by
        rw [one_mul]
        rfl

theorem oneParticleMeasure_position_closedBall_le_of_density_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : GPack α T f lawN lawD)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ζ : Pos) {c : ℝ} (hc : 0 ≤ c)
    {Mρ : ℝ} (hMρ0 : 0 ≤ Mρ)
    (hMρ : ∀ x : Pos, ∫ v : Pos, lawD s (x, v) ∂(volume : Measure Pos) ≤ Mρ) :
    oneParticleMeasure (lawD s) {z : Phase | position z ∈ Metric.closedBall ζ c} ≤
      ENNReal.ofReal (10 * Mρ * c ^ 3) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hfcont : Continuous (lawD s) :=
    (hf.lawD_cont s hsprof)
  have hfmeas : Measurable fun z : Phase => ENNReal.ofReal (lawD s z) :=
    hfcont.measurable.ennreal_ofReal
  let Cset : Set Phase := {z : Phase | position z ∈ Metric.closedBall ζ c}
  have hCmeas : MeasurableSet Cset := by
    have : Cset = position ⁻¹' Metric.closedBall ζ c := rfl
    rw [this]
    exact Metric.isClosed_closedBall.measurableSet.preimage continuous_fst.measurable
  have hCballmeas : MeasurableSet (Metric.closedBall ζ c : Set Pos) :=
    Metric.isClosed_closedBall.measurableSet
  have hinner : ∀ x : Pos,
      (∫⁻ v : Pos, Cset.indicator (fun z : Phase => ENNReal.ofReal (lawD s z)) (x, v)
          ∂(volume : Measure Pos)) ≤
        (Metric.closedBall ζ c).indicator (fun _ : Pos => ENNReal.ofReal Mρ) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall ζ c
    · rw [Set.indicator_of_mem hx]
      have hEq : (fun v : Pos =>
            Cset.indicator (fun z : Phase => ENNReal.ofReal (lawD s z)) (x, v)) =
          fun v : Pos => ENNReal.ofReal (lawD s (x, v)) := by
        funext v
        rw [Set.indicator_of_mem (show (x, v) ∈ Cset from hx)]
      rw [hEq]
      have hint : Integrable (fun v : Pos => lawD s (x, v)) (volume : Measure Pos) :=
        hf.lawD_spatial_integrable hsprof x
      have hnn : 0 ≤ᵐ[volume] fun v : Pos => lawD s (x, v) :=
        Filter.Eventually.of_forall fun v =>
          (hf.lawD_nonneg hsprof (x, v))
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
      exact ENNReal.ofReal_le_ofReal (hMρ x)
    · rw [Set.indicator_of_notMem hx]
      have hzero : ∀ v : Pos,
          Cset.indicator (fun z : Phase => ENNReal.ofReal (lawD s z)) (x, v) = 0 := by
        intro v
        rw [Set.indicator_of_notMem]
        intro hmem
        exact hx hmem
      simp [hzero]
  rw [oneParticleMeasure_apply hCmeas]
  rw [phase_setLIntegral_eq_iterated (lawD s) hCmeas hfmeas]
  have houter : (∫⁻ x : Pos, ∫⁻ v : Pos,
        Cset.indicator (fun z : Phase => ENNReal.ofReal (lawD s z)) (x, v)
          ∂(volume : Measure Pos) ∂(volume : Measure Pos)) ≤
      ∫⁻ x : Pos, (Metric.closedBall ζ c).indicator (fun _ : Pos => ENNReal.ofReal Mρ) x
        ∂(volume : Measure Pos) :=
    lintegral_mono hinner
  have hclosed : (∫⁻ x : Pos, (Metric.closedBall ζ c).indicator
        (fun _ : Pos => ENNReal.ofReal Mρ) x ∂(volume : Measure Pos)) =
      ENNReal.ofReal Mρ * volume (Metric.closedBall ζ c : Set Pos) := by
    rw [lintegral_indicator hCballmeas (fun _ : Pos => ENNReal.ofReal Mρ)]
    rw [setLIntegral_const]
  have hball := volume_closedBall_le_ofReal ζ hc
  have hstep : (∫⁻ x : Pos, (Metric.closedBall ζ c).indicator
        (fun _ : Pos => ENNReal.ofReal Mρ) x ∂(volume : Measure Pos)) ≤
      ENNReal.ofReal (10 * Mρ * c ^ 3) := by
    rw [hclosed]
    calc ENNReal.ofReal Mρ * volume (Metric.closedBall ζ c : Set Pos)
        ≤ ENNReal.ofReal Mρ * ENNReal.ofReal (10 * c ^ 3) :=
          mul_le_mul_right hball (ENNReal.ofReal Mρ)
      _ = ENNReal.ofReal (Mρ * (10 * c ^ 3)) := by
          rw [ENNReal.ofReal_mul hMρ0]
      _ = ENNReal.ofReal (10 * Mρ * c ^ 3) := by
          congr 1; ring
  exact le_trans houter hstep

end RieszChaos.ProofsB.S7
