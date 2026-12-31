module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7RowFibre.S5.Uniform.UniformSection
public import RieszChaos.ProofsB.TwoLaw.M7RowFibreS5UniformPositionRowGood
public import RieszChaos.ProofsB.TwoLaw.S5FiniteStepS5FiniteStepGeom01
public import RieszChaos.ProofsB.TwoLaw.S5RadiusOneRadiusOnePrelim

/-! Version for two laws of
`RieszChaos.ProofsB.M7RowFibre.S5.Uniform.UniformSection`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.M2RadiusOne
open RieszChaos.ProofsB.S5TwoPreimage

set_option maxHeartbeats 600000 in

theorem m7rf_eventually_fiberGoodZone_section_deriv_close_twentieth_uniform_gen
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f)
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hf : GPath α T f)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) T →
      ∀ (i j : Fin N), i ≠ j → ∀ (Z : Config N) (n : ℕ), 1 ≤ n →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        ∀ z' ∈ m7rf_fiberGoodZone (χ := χ) (row := row) flow n s N i j Z,
          (‖fderiv ℝ (fun x' : Pos =>
              fiberX α χ row flow n s N i j u Z (x', velocity z'))
              (position z') - (1 : Pos →L[ℝ] Pos)‖ ≤ (1 / 20 : ℝ)) ∧
          (‖fderiv ℝ (fun v' : Pos =>
              fiberX α χ row flow n s N i j u Z (position z', v'))
              (velocity z') - u • (1 : Pos →L[ℝ] Pos)‖ ≤ u / 20) := by
  let M : ℝ := forceOrderOneMajorant α χ hχ row
  let Dind : ℝ := m2IndependentDerivBound_gen (α := α) (T := T) (f := f) hf
  let Dbound : ℝ := max Dind 4
  have hDind0 : 0 ≤ Dind :=
    m2IndependentDerivBound_nonneg_gen (α := α) (T := T) (f := f) hf
  have hDbound0 : 0 ≤ Dbound := le_trans hDind0 (le_max_left _ _)
  have hM0 : 0 ≤ M := forceOrderOneMajorant_nonneg hα hχ row hd
  
  have hlim : Tendsto (fun N : ℕ =>
      9 * M * Dbound * (2 * predictionTarget row N 0)) atTop (𝓝 0) := by
    have h := (tendsto_predictionTarget_zero_zero row hrow).const_mul
      (9 * M * Dbound * 2)
    have h' : (fun N : ℕ => 9 * M * Dbound * 2 * predictionTarget row N 0) =
        fun N : ℕ => 9 * M * Dbound * (2 * predictionTarget row N 0) := by
      funext N; ring
    rw [h'] at h
    simpa using h
  have hSmall : ∀ᶠ N : ℕ in atTop,
      9 * M * Dbound * (2 * predictionTarget row N 0) ≤ (1 / 20 : ℝ) := by
    have hle := hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))
    filter_upwards [hle] with N hN
    exact hN
  have hT : 0 ≤ T := hf.hT.le
  filter_upwards [eventually_ge_atTop 1,
    m7rf_eventually_fiberGoodZone_position_perturbation_gen
      (flow := flow) hα hχ hf hrow hd hdα,
    hSmall] with N hN hPos hSmallN
  intro s hs i j hij Z n hn u hu z' hz'
  have hhpos : 0 < signH row N := signH_pos'' row hN
  have huIcc : u ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hu.1.le, hu.2⟩
  
  have hδ : ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp
      (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
        (scalePhase (signBPrime row N) (signH row N) z') -
      freeScaledCLM (signH row N) u)‖ ≤
      (u / signH row N) * (9 * M * Dbound * (2 * predictionTarget row N 0)) := by
    have h := hPos s hs hT i j hij Z n hn n hn le_rfl u huIcc z' hz'
    simpa [M, Dbound, Dind] using h
  
  obtain ⟨H, _⟩ := testedFamily_step_inputs_all_gen (α := α) (T := T) (f := f)
    (Φ := flow.Φ) (χ := χ) hα hχ hf flow.characteristic hrow hd hdα hN hs hT
    n i j j Z (Or.inr rfl)
  have hcd : ContDiff ℝ 1 (scaledPath (signBPrime row N) (signH row N)
      (testedFamily α χ row flow.Φ n s N i j j Z n) u) :=
    (H n).contDiff u huIcc
  have hΓ : HasFDerivAt (scaledPath (signBPrime row N) (signH row N)
      (testedFamily α χ row flow.Φ n s N i j j Z n) u)
      (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row flow.Φ n s N i j j Z n) u)
        (scalePhase (signBPrime row N) (signH row N) z'))
      (scalePhase (signBPrime row N) (signH row N) z') :=
    (hcd.differentiable (by simp) (scalePhase (signBPrime row N) (signH row N) z')).hasFDerivAt
  have hx := fiberX_x_deriv_close_of_scaled_pos (flow := flow) (n := n) (s := s)
    (N := N) (i := i) (j := j) hij hN hΓ hδ
  have hv := fiberX_v_deriv_close_of_scaled_pos (flow := flow) (n := n) (s := s)
    (N := N) (i := i) (j := j) hij hN hΓ hδ
  have hratio : u / signH row N ≤ 1 := (div_le_one hhpos).mpr hu.2
  have hδle : (u / signH row N) *
      (9 * M * Dbound * (2 * predictionTarget row N 0)) ≤ (1 / 20 : ℝ) := by
    have hc0 : 0 ≤ 9 * M * Dbound * (2 * predictionTarget row N 0) := by
      have ht0 : 0 ≤ predictionTarget row N 0 :=
        (predictionTarget_pos row hrow hN 0).le
      positivity
    calc (u / signH row N) * (9 * M * Dbound * (2 * predictionTarget row N 0))
        ≤ 1 * (9 * M * Dbound * (2 * predictionTarget row N 0)) :=
          mul_le_mul_of_nonneg_right hratio hc0
      _ ≤ (1 / 20 : ℝ) := by simpa using hSmallN
  have hδu : signH row N * ((u / signH row N) *
      (9 * M * Dbound * (2 * predictionTarget row N 0))) ≤ u / 20 := by
    have heq : signH row N * ((u / signH row N) *
        (9 * M * Dbound * (2 * predictionTarget row N 0))) =
        u * (9 * M * Dbound * (2 * predictionTarget row N 0)) := by
      field_simp [hhpos.ne']
    rw [heq]
    have h3 : u / 20 = u * (1 / 20 : ℝ) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left hSmallN hu.1.le
  constructor
  · exact hx.trans hδle
  · exact hv.trans hδu

end RieszChaos.ProofsB.S5Uniform
