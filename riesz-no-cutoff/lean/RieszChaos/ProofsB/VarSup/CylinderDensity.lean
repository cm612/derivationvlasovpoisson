module

public import RieszChaos.ProofsB.VarSup.CylinderApprox
public import RieszChaos.ProofsB.VarSup.ProjectionCut
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology

/-- An integrable exponential of an almost-sure cylinder limit can be
approximated in integral absolute error by a bounded nonnegative cylinder. -/
theorem varSup_cylinder_density {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : ι → Ω → ℝ} (hf : ∀ i, Measurable (F i))
    {X : Ω → ℝ} (hx : VarSupApprox μ F X) (hi : Integrable (fun z => Real.exp (X z)) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (a : Fin d → ι) (H : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ),
      (∀ x, 0 ≤ H x) ∧
      (∫ z, |Real.exp (X z) - H (WithLp.toLp 2 (fun i => F (a i) z))| ∂μ) < ε := by
  obtain ⟨U, hU, hUX⟩ := hx
  let V (z : Ω) := Real.exp (X z)
  obtain ⟨K, hK, hcut⟩ := varSup_projection_cut (X := V) hi
    (fun z => (Real.exp_pos (X z)).le) (half_pos hε)
  let Q (z : Ω) := min (V z) K
  let Qn (n : ℕ) (z : Ω) := min (Real.exp (U n z)) K
  have hQmeas : AEMeasurable Q μ := hi.aemeasurable.min aemeasurable_const
  have hQnmeas (n : ℕ) : AEMeasurable (Qn n) μ :=
    ((Real.continuous_exp.measurable.comp (varSup_cylinder_meas (hU n) hf)).min
      measurable_const).aemeasurable
  have hQ₀ (z : Ω) : 0 ≤ Q z := le_min (Real.exp_pos _).le hK.le
  have hQn₀ (n : ℕ) (z : Ω) : 0 ≤ Qn n z := le_min (Real.exp_pos _).le hK.le
  have hQK (z : Ω) : Q z ≤ K := min_le_right _ _
  have hQnK (n : ℕ) (z : Ω) : Qn n z ≤ K := min_le_right _ _
  have hQ : Integrable Q μ := (integrable_const K).mono' hQmeas.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hQ₀ z)]; exact hQK z)
  have hQn (n : ℕ) : Integrable (Qn n) μ :=
    (integrable_const K).mono' (hQnmeas n).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hQn₀ n z)]; exact hQnK n z)
  have hlim : Tendsto (fun n => ∫ z, |Q z - Qn n z| ∂μ) atTop (𝓝 0) := by
    have hzero : (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 := integral_zero Ω ℝ
    rw [← hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ => K) ?_ (integrable_const K) ?_ ?_
    · intro n
      exact ((hQ.sub (hQn n)).abs).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_le]
      exact ⟨by linarith [hQ₀ z, hQnK n z], by linarith [hQn₀ n z, hQK z]⟩
    · filter_upwards [hUX] with z hz
      have hclip : Tendsto (fun n => Qn n z) atTop (𝓝 (Q z)) :=
        hz.rexp.min tendsto_const_nhds
      have hconst : Tendsto (fun _ : ℕ => Q z) atTop (𝓝 (Q z)) := tendsto_const_nhds
      simpa only [sub_self, abs_zero] using (hconst.sub hclip).abs
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (half_pos hε)).exists
  have hgap : (∫ z, |V z - Q z| ∂μ) < ε / 2 := by
    have hEq (z : Ω) : |V z - Q z| = V z - Q z :=
      abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))
    simp_rw [hEq]
    rw [integral_sub hi hQ]
    change (∫ z, V z ∂μ) - ε / 2 < ∫ z, Q z ∂μ at hcut
    linarith
  have herror : (∫ z, |V z - Qn n z| ∂μ) < ε := by
    have hsum : (∫ z, |V z - Qn n z| ∂μ) ≤
        (∫ z, |V z - Q z| ∂μ) + ∫ z, |Q z - Qn n z| ∂μ := by
      have h₁ : Integrable (fun z => |V z - Q z|) μ := (hi.sub hQ).abs
      have h₂ : Integrable (fun z => |Q z - Qn n z|) μ := (hQ.sub (hQn n)).abs
      calc
        _ ≤ ∫ z, (fun z => |V z - Q z|) z + (fun z => |Q z - Qn n z|) z ∂μ := by
          apply integral_mono (hi.sub (hQn n)).abs (h₁.add h₂)
          intro z
          change |V z - Qn n z| ≤ |V z - Q z| + |Q z - Qn n z|
          simpa only [sub_add_sub_cancel] using abs_add_le (V z - Q z) (Q z - Qn n z)
        _ = _ := integral_add h₁ h₂
    linarith
  obtain ⟨d, a, g, hg, he⟩ := hU n
  let G (x : EuclideanSpace ℝ (Fin d)) := min (Real.exp (g (WithLp.ofLp x))) K
  have hG : Continuous G :=
    (Real.continuous_exp.comp (hg.comp (EuclideanSpace.equiv (Fin d) ℝ).continuous)).min
      continuous_const
  have hG₀ (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ G x := le_min (Real.exp_pos _).le hK.le
  let H := BoundedContinuousFunction.ofNormedAddCommGroup G hG K (fun x => by
    rw [Real.norm_of_nonneg (hG₀ x)]
    exact min_le_right _ _)
  refine ⟨d, a, H, hG₀, ?_⟩
  have hEval (z : Ω) : H (WithLp.toLp 2 (fun i => F (a i) z)) = Qn n z := by
    change min (Real.exp (g (fun i => F (a i) z))) K = min (Real.exp (U n z)) K
    rw [he z]
  simpa only [hEval] using herror

end RieszChaos.ProofsB
