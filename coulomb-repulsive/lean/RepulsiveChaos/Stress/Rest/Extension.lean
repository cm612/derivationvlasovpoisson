module
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- A1. Integrate the clamped continuous derivative. This gives the same
tangent-affine extension with no endpoint differentiability ambiguity,
including the singleton interval. -/
theorem c1_extension {f f' : ℝ → ℝ} {T M : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t) (hc : ContinuousOn f' (Icc 0 T))
    (hM : ∀ t ∈ Icc 0 T, |f' t| ≤ M) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ (∀ t ∈ Icc 0 T, g t = f t) ∧
      (∀ t ∈ Icc 0 T, deriv g t = f' t) ∧ ∀ t, |deriv g t| ≤ M := by
  let k : ℝ → ℝ := fun t => max 0 (min T t)
  have hk : Continuous k := continuous_const.max (continuous_const.min continuous_id)
  have hk_mem (t : ℝ) : k t ∈ Icc 0 T :=
    ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
  have hk_eq (t : ℝ) (ht : t ∈ Icc 0 T) : k t = t := by
    dsimp [k]; rw [min_eq_right ht.2,max_eq_right ht.1]
  let D : ℝ → ℝ := f' ∘ k
  have hD : Continuous D := hc.comp_continuous hk hk_mem
  let g : ℝ → ℝ := fun t => f 0+∫ u in (0:ℝ)..t,D u
  have hg (t : ℝ) : HasDerivAt g (D t) t := by
    have h := intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable 0 t)
      hD.stronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt
    exact h.const_add _
  have hge (t : ℝ) (ht : t ∈ Icc 0 T) : deriv g t = f' t := by rw [(hg t).deriv]; exact congrArg f' (hk_eq t ht)
  have hC : ContDiff ℝ 1 g := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hg t).differentiableAt,?_⟩
    have he : deriv g = D := funext fun t => (hg t).deriv
    rw [he]; exact hD
  have hsame (t : ℝ) (ht : t ∈ Icc 0 T) : g t = f t := by
    let d := fun x => g x-f x
    have hd (u : ℝ) (hu : u ∈ Icc 0 T) : HasDerivWithinAt d 0 (Icc 0 T) u := by
      have h := (hg u).hasDerivWithinAt.sub (hf u hu)
      have he : D u-f' u = 0 := by simp [D,hk_eq u hu]
      rw [he] at h
      exact h
    have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C:=0) hd
      (fun u hu => by simp) (convex_Icc 0 T) (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩) ht
    have hd0 : d 0 = 0 := by simp [d,g]
    rw [hd0,sub_zero,zero_mul] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  exact ⟨g,hC,hsame,hge,fun t => by rw [(hg t).deriv]; exact hM _ (hk_mem t)⟩

end RepulsiveChaos.StressRest
