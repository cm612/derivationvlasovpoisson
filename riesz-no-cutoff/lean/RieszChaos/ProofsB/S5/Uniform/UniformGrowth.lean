module

public import RieszChaos.ProofsB.S5.Uniform.UniformFactor
public import RieszChaos.ProofsB.S5.Assembly.S5FiberAssembly
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos
open RieszChaos.ProofsB.M2RadiusOne

set_option maxHeartbeats 400000 in
/-- Uniform version of `radiusOneDelta`: the global majorant factor replaces
the row-sum target, and the perturbation carries the factor `q/h` separately. -/
noncomputable def radiusOneDeltaUniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    (row : ScalesRow) (N : ℕ) (C1 : ℝ) : ℝ :=
  C1 * max (m2IndependentDerivBound (α := α) (T := T) (f := f) hf) 4 *
    (signH row N) ^ 2 *
    (1 + max 1 (signB row N ^ (-(3 - (row.d : ℝ)))))

/-- The global-majorant coefficient obtained from the factorized one-step
bound actually grows, so replacing the row-sum majorant by the global
`predictionM` bound does not give a uniform small perturbation. -/
lemma signH_sq_mul_Mbar_tendsto_atTop
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ => (signH row N) ^ 2 *
      (1 + max 1 (signB row N ^ (-(3 - (row.d : ℝ)))))) atTop atTop := by
  let p : ℝ := 2 * (row.h : ℝ) - (row.b : ℝ) * (3 - (row.d : ℝ))
  have hp : p < 0 := by
    rcases hrow with rfl | rfl
    · dsimp only [p]; norm_num [scalesRowSubcritical]
    · dsimp only [p]; norm_num [scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) ^ (-p)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < -p)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsqpow : ∀ N : ℕ, 1 ≤ N →
      (signH row N) ^ 2 * (signB row N ^ (-(3 - (row.d : ℝ)))) =
        (N : ℝ) ^ (-p) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (show 0 < N by omega)
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := hNpos.le
    have hhEq : signH row N = (N : ℝ) ^ (-(row.h : ℝ)) := by
      simp [signH, lengthScale]
    have hbEq : signB row N = (N : ℝ) ^ (-(row.b : ℝ)) := by
      simp [signB, lengthScale]
    rw [hhEq, hbEq]
    have h1 : ((N : ℝ) ^ (-(row.h : ℝ))) ^ 2 =
        (N : ℝ) ^ (-(row.h : ℝ) * 2) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (-(row.h : ℝ))) 2]
      exact (Real.rpow_mul hN0 (-(row.h : ℝ)) 2).symm
    have h2 : ((N : ℝ) ^ (-(row.b : ℝ))) ^ (-(3 - (row.d : ℝ))) =
        (N : ℝ) ^ (-(row.b : ℝ) * -(3 - (row.d : ℝ))) :=
      (Real.rpow_mul hN0 (-(row.b : ℝ)) (-(3 - (row.d : ℝ)))).symm
    rw [h1, h2, ← Real.rpow_add hNpos]
    congr 1
    dsimp [p]
    ring
  have hX : Tendsto (fun N : ℕ => (signH row N) ^ 2 *
      (signB row N ^ (-(3 - (row.d : ℝ))))) atTop atTop := by
    refine Filter.Tendsto.congr' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hsqpow N hN).symm
  have hle : ∀ᶠ N : ℕ in atTop,
      (signH row N) ^ 2 * (signB row N ^ (-(3 - (row.d : ℝ)))) ≤
        (signH row N) ^ 2 *
          (1 + max 1 (signB row N ^ (-(3 - (row.d : ℝ))))) := by
    refine Filter.Eventually.of_forall fun N => ?_
    have hh2 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
    have hxle : signB row N ^ (-(3 - (row.d : ℝ))) ≤
        1 + max 1 (signB row N ^ (-(3 - (row.d : ℝ)))) := by
      have := le_max_right (1 : ℝ) (signB row N ^ (-(3 - (row.d : ℝ))))
      linarith
    exact mul_le_mul_of_nonneg_left hxle hh2
  exact tendsto_atTop_mono' atTop hle hX

end RieszChaos.ProofsB.S5Uniform

namespace RieszChaos.ProofsB.S5Uniform

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S7
open RieszChaos.ProofsB.M2RadiusOne
open RieszChaos.ProofsB.S5TwoPreimage

