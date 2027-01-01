module

public import VPFPChaos.Tracking.A3.PotentialC1
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A3 gradient bridge: differentiating a convolution potential

For a smooth field `K : ℝ³ → ℝ³` with symmetric derivative and a smooth compactly
supported field `g`, the potential `y ↦ ∫ x, ⟨K (y - x), g x⟩ dx` has derivative
`h ↦ ∫ x, ⟨fderiv K (y - x) h, g x⟩ dx = ⟨∫ x, fderiv K (y - x) (g x) dx, h⟩`.
This identifies the gradient of the smoothed Coulomb potential `trkA2_K φ a` with the
regularised second Riesz transform `trkA2_DKQ`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology Classical ContDiff

open VPFPChaos.Tracking.Interface

/-- The vector field `y ↦ ∫ x, fderiv K (y - x) (g x) dx`. -/
noncomputable def trkA3_DKconv (K : Pos → Pos) (g : Pos → Pos) (y : Pos) : Pos :=
  ∫ x : Pos, fderiv ℝ K (y - x) (g x)

/-- Derivative of `y ↦ ⟨K (y - a), c⟩` in terms of `fderiv K`. -/
lemma trkA3_fderiv_inner_shift {K : Pos → Pos} (hK : ContDiff ℝ ∞ K) (y a : Pos) (c : Pos) :
    fderiv ℝ (fun y : Pos => inner ℝ (K (y - a)) c) y =
      (innerSL ℝ c).comp (fderiv ℝ K (y - a)) := by
  have hKd : DifferentiableAt ℝ K (y - a) :=
    (hK.differentiable (by simp)) (y - a)
  have hsub : HasFDerivAt (fun y : Pos => y - a) (ContinuousLinearMap.id ℝ Pos) y := by
    simpa using (hasFDerivAt_id y).sub_const a
  have hcomp : HasFDerivAt (fun y : Pos => K (y - a)) (fderiv ℝ K (y - a)) y :=
    hKd.hasFDerivAt.comp y hsub
  have hinner : HasFDerivAt (fun y : Pos => inner ℝ (K (y - a)) c)
      ((innerSL ℝ c).comp (fderiv ℝ K (y - a))) y := by
    have h := ((innerSL ℝ c).hasFDerivAt).comp y hcomp
    simpa [Function.comp_def, innerSL_apply_apply, real_inner_comm] using h
  exact hinner.fderiv

/-- Derivative of the convolution potential `y ↦ ∫ x, ⟨K (y - x), g x⟩ dx` for a
smooth field `K` with symmetric derivative. -/
theorem trkA3_hasFDerivAt_convPotential {K : Pos → Pos} (hK : ContDiff ℝ ∞ K)
    (hKsymm : ∀ (x v w : Pos), inner ℝ (fderiv ℝ K x v) w = inner ℝ (fderiv ℝ K x w) v)
    {g : Pos → Pos} (hg : ContDiff ℝ ∞ g) (hgsupp : HasCompactSupport g) (y : Pos) :
    HasFDerivAt (fun y : Pos => ∫ x : Pos, inner ℝ (K (y - x)) (g x))
      (innerSL ℝ (trkA3_DKconv K g y)) y := by
  classical
  let F : Pos → Pos → ℝ := fun y x => inner ℝ (K (y - x)) (g x)
  let s : Set Pos := tsupport g
  have hsmeas : MeasurableSet s := hgsupp.isCompact.isClosed.measurableSet
  have hsm : volume s ≠ ⊤ := hgsupp.isCompact.measure_lt_top.ne
  have hcontK : Continuous (fderiv ℝ K) := hK.continuous_fderiv (by simp)
  have hgcont : Continuous g := hg.continuous
  have hF1 : ContinuousOn (Function.uncurry F) (Set.univ ×ˢ s) := by
    have h : ContDiff ℝ ∞ (Function.uncurry F) := by
      have h1 : ContDiff ℝ ∞ (fun p : Pos × Pos => K (p.1 - p.2)) :=
        hK.comp (contDiff_fst.sub contDiff_snd)
      have h2 : ContDiff ℝ ∞ (fun p : Pos × Pos => g p.2) := hg.comp contDiff_snd
      exact ContDiff.inner ℝ h1 h2
    exact h.continuous.continuousOn
  have hF2 : ∀ a ∈ s, DifferentiableOn ℝ (fun y : Pos => F y a) Set.univ := by
    intro a ha
    have h1 : ContDiff ℝ ∞ (fun y : Pos => K (y - a)) :=
      hK.comp (contDiff_id.sub contDiff_const)
    have h2 : ContDiff ℝ ∞ (fun _ : Pos => g a) := contDiff_const
    have h3 : ContDiff ℝ ∞ (fun y : Pos => F y a) := ContDiff.inner ℝ h1 h2
    exact (h3.differentiable (by simp)).differentiableOn
  have hF3 : ContinuousOn
      (fun x : Pos × Pos => fderiv ℝ (fun y : Pos => F y x.2) x.1) (Set.univ ×ˢ s) := by
    have hformula : ∀ p : Pos × Pos,
        fderiv ℝ (fun y : Pos => F y p.2) p.1 =
          (innerSL ℝ (g p.2)).comp (fderiv ℝ K (p.1 - p.2)) := by
      intro p
      exact trkA3_fderiv_inner_shift hK p.1 p.2 (g p.2)
    have hcont : Continuous (fun p : Pos × Pos =>
        (innerSL ℝ (g p.2)).comp (fderiv ℝ K (p.1 - p.2))) := by
      have h1 : Continuous (fun p : Pos × Pos => innerSL ℝ (g p.2)) :=
        ((innerSL ℝ).continuous).comp (hgcont.comp continuous_snd)
      have h2 : Continuous (fun p : Pos × Pos => fderiv ℝ K (p.1 - p.2)) :=
        hcontK.comp (continuous_fst.sub continuous_snd)
      exact h1.clm_comp h2
    refine ContinuousOn.congr hcont.continuousOn ?_
    intro p hp
    exact hformula p
  have hmain := hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := (volume : Measure Pos)) (F := F) (x₀ := y) (u := Set.univ) (k := s) (s := s)
    (by simp) hgsupp.isCompact hsmeas hsm (subset_rfl) hF1 hF2 hF3
  have hset : ∀ z : Pos, ∫ x : Pos, F z x ∂volume = ∫ x in s, F z x ∂volume := by
    intro z
    have hzero : ∀ x ∉ s, F z x = 0 := by
      intro x hx
      have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [F, hg0]
    rw [← integral_indicator hsmeas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ s
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hzero x hx]
  have hmain' : HasFDerivAt (fun y : Pos => ∫ x : Pos, F y x ∂volume)
      (∫ x in s, fderiv ℝ (fun y : Pos => F y x) y ∂volume) y := by
    have heq : (fun z : Pos => ∫ x in s, F z x ∂volume) =
        (fun z : Pos => ∫ x : Pos, F z x ∂volume) := funext fun z => (hset z).symm
    rw [heq] at hmain
    exact hmain
  have hderiv_int : (∫ x in s, fderiv ℝ (fun y : Pos => F y x) y ∂volume) =
      innerSL ℝ (trkA3_DKconv K g y) := by
    have h1 : ∫ x in s, fderiv ℝ (fun y : Pos => F y x) y ∂volume =
        ∫ x in s, (innerSL ℝ (g x)).comp (fderiv ℝ K (y - x)) ∂volume := by
      refine setIntegral_congr_fun hsmeas fun x hx => ?_
      exact trkA3_fderiv_inner_shift hK y x (g x)
    rw [h1]
    let T : Pos → (Pos →L[ℝ] ℝ) := fun x => (innerSL ℝ (g x)).comp (fderiv ℝ K (y - x))
    have hzero : ∀ x ∉ s, T x = 0 := by
      intro x hx
      have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [T, hg0]
    have h2 : ∫ x in s, T x ∂volume = ∫ x : Pos, T x ∂volume := by
      rw [← integral_indicator hsmeas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ s
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hzero x hx]
    change ∫ x in s, T x ∂volume = innerSL ℝ (trkA3_DKconv K g y)
    rw [h2]
    have hTcont : Continuous T := by
      have h1 : Continuous (fun x : Pos => innerSL ℝ (g x)) :=
        ((innerSL ℝ).continuous).comp hgcont
      have h2 : Continuous (fun x : Pos => fderiv ℝ K (y - x)) :=
        hcontK.comp (continuous_const.sub continuous_id)
      exact h1.clm_comp h2
    have hTsupp : HasCompactSupport T := by
      refine HasCompactSupport.of_support_subset_isCompact hgsupp.isCompact ?_
      intro x hx
      by_contra hxnot
      exact hx (hzero x hxnot)
    have hTint : Integrable T (volume : Measure Pos) :=
      hTcont.integrable_of_hasCompactSupport hTsupp
    have hVint : Integrable (fun x : Pos => fderiv ℝ K (y - x) (g x))
        (volume : Measure Pos) := by
      have hcont : Continuous (fun x : Pos => fderiv ℝ K (y - x) (g x)) :=
        (hcontK.comp (continuous_const.sub continuous_id)).clm_apply hgcont
      have hsupp : HasCompactSupport (fun x : Pos => fderiv ℝ K (y - x) (g x)) := by
        refine HasCompactSupport.of_support_subset_isCompact hgsupp.isCompact ?_
        intro x hx
        by_contra hxnot
        have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hxnot
        exact hx (by simp [hg0])
      exact hcont.integrable_of_hasCompactSupport hsupp
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.integral_apply hTint v]
    have hpt : ∀ x : Pos, T x v = inner ℝ (fderiv ℝ K (y - x) (g x)) v := by
      intro x
      have h1 : T x v = inner ℝ (g x) (fderiv ℝ K (y - x) v) := by
        simp only [T, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [h1, real_inner_comm, hKsymm (y - x) v (g x)]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
    have hci := integral_inner (𝕜 := ℝ) hVint v
    have hpt2 : ∀ x : Pos, inner ℝ (fderiv ℝ K (y - x) (g x)) v =
        inner ℝ v (fderiv ℝ K (y - x) (g x)) := fun x => real_inner_comm _ _
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt2), hci, innerSL_apply_apply,
      real_inner_comm]
    rfl
  rw [hderiv_int] at hmain'
  exact hmain'

end VPFPChaos.Tracking.A3
