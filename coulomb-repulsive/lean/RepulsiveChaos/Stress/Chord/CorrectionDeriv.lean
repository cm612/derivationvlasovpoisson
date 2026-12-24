module
public import RepulsiveChaos.Stress.Chord.CorrectionLocal
public import RepulsiveChaos.Stress.Rest.PairSpecialize
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section
namespace RepulsiveChaos.StressChord
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- Smooth dependence on the two endpoint velocities, direction, and
two projected space-time points, before composing with the AC path. -/
abbrev CIState (d : ℕ) := Pos × Pos × Pos × Space (d+1) × Space (d+1)

noncomputable def ciStateInner {d : ℕ} (P : CoordinateProj d) (b : Frame) (φ : Space (d+1) → ℝ)
    (q : CIState d × ℝ) : ℝ :=
  inner ℝ (locSecond P b (chord q.2 q.1.1 q.1.2.1) q.1.2.2.1)
    (gradient φ (chord q.2 q.1.2.2.2.1 q.1.2.2.2.2))

theorem ciStateInner_smooth {d : ℕ} (P : CoordinateProj d) (b : Frame)
    {φ : Space (d+1) → ℝ} (hφ : AdmissibleTest φ) : ContDiff ℝ 1 (ciStateInner P b φ) := by
  have hA : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (locA P b))) :=
    ((locA_contDiff P b).fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hV : ContDiff ℝ 1 (fun q : CIState d × ℝ => chord q.2 q.1.1 q.1.2.1) := by
    unfold chord; fun_prop
  have hn : ContDiff ℝ 1 (fun q : CIState d × ℝ => q.1.2.2.1) := by fun_prop
  have hZ : ContDiff ℝ 1 (fun q : CIState d × ℝ => chord q.2 q.1.2.2.2.1 q.1.2.2.2.2) := by
    unfold chord; fun_prop
  unfold ciStateInner
  simp_rw [StressRest.locSecond_eq]
  have hgrad : ContDiff ℝ 1 (gradient φ) := (gradient_contDiff hφ).of_le (by simp)
  exact (((hA.comp hV).clm_apply hn).clm_apply hn).inner ℝ (hgrad.comp hZ)

/-- The C¹ parameter integral is C¹; the AC chain rule then applies directly.
This applies both to the correction integrand and a direction-frozen variant. -/
theorem ac_parametric_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ 1 f) {z : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hz : AbsolutelyContinuousOnInterval z 0 T) :
    AbsolutelyContinuousOnInterval (fun τ => ∫ u in Icc (0:ℝ) 1, f (z τ,u)) 0 T := by
  let F := fun x : E => fun u : ℝ => f (x,u)
  have hf' : ContDiff ℝ 1 F.uncurry := hf
  have hF : ContDiff ℝ 1 (fun x => ∫ u in Icc (0:ℝ) 1,F x u) :=
    hf'.parametric_integral (μ := volume) isCompact_Icc (Subset.rfl) (by simp [Real.volume_Icc])
  exact ac_comp_contDiffOn isOpen_univ hF.contDiffOn hT hz (fun _ _ => mem_univ _)

theorem hasDerivAt_parametric_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ 1 f) {z : ℝ → E} {τ : ℝ} {v : E}
    (hz : HasDerivAt z v τ) :
    HasDerivAt (fun t => ∫ u in Icc (0:ℝ) 1,f (z t,u))
      (∫ u in Icc (0:ℝ) 1,fderiv ℝ (fun x => f (x,u)) (z τ) v) τ := by
  let F := fun x : E => fun u : ℝ => f (x,u)
  have hd := hasFDerivAt_integral_of_contDiffOn (μ:=volume)
    (f := F) (x₀ := z τ) (u := univ) (k := Icc (0:ℝ) 1) (s := Icc (0:ℝ) 1)
    univ_mem isCompact_Icc (by simp [Real.volume_Icc]) Subset.rfl (hf.contDiffOn)
  have hh := hd.comp_hasDerivAt τ hz
  have hc : Continuous (fun u : ℝ => fderiv ℝ (fun x => f (x,u)) (z τ)) := by
    have hf' : ContDiffOn ℝ 1 F.uncurry ((univ : Set E) ×ˢ (univ : Set ℝ)) := hf.contDiffOn
    have hc' := (hf'.fderiv_left isOpen_univ (n := 0)).continuousOn
    exact hc'.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨mem_univ _,mem_univ _⟩)
  have hi : IntegrableOn (fun u : ℝ => fderiv ℝ (fun x => F x u) (z τ)) (Icc (0:ℝ) 1) volume :=
    hc.continuousOn.integrableOn_Icc
  rw [ContinuousLinearMap.integral_apply hi] at hh
  exact hh

end RepulsiveChaos.StressChord
