module

public import RieszChaos.Setting.Prelude
public import RieszChaos.ProofsB.RieszFlowAux
public import CoulombCutoff.Infra.Flow.Dependence
public import CoulombCutoff.Infra.Flow.Existence
public import CoulombCutoff.Infra.Flow.Group
public import CoulombCutoff.Infra.Flow.Liouville
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Auxiliary flow facts for `exists_regularisedParticleFlow`

This module has no dependency on `RieszChaos.Soft.*`, so it can be imported
from `RieszChaos/Soft/Setup.lean` without a cycle.  It proves that the
regularised kernel `regularisedKernel 2 χ d` is globally Lipschitz for
`SmoothCutoff χ` and `0 ≤ d`, and hence that the associated particle field
`ProofsB.regField (regularisedKernel 2 χ d)` has a global volume-preserving
flow with all the fields required by `IsRegularisedParticleFlow`.

The Lipschitz estimate is the direct adaptation of the private proof
`exists_variantKernel_lipschitz` in `Information/VariantPower.lean` to the
standing cutoff conventions (`χ = 1` near zero, `χ = 0` at infinity).
-/

@[expose] public section

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

/-- Locally `C¹` away from the origin for the regularised kernel at `d > 0`. -/
private lemma regularisedKernel_contDiffAt {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {d : ℝ} (hd : 0 < d) {x : Pos} (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (regularisedKernel 2 χ d) x := by
  have hr : 0 < ‖x‖ / d := div_pos (norm_pos_iff.mpr hx) hd
  have hχat : ContDiffAt ℝ 1 χ (‖x‖ / d) :=
    (hχ.contDiffOn.of_le (by simp)).contDiffAt (Ici_mem_nhds hr)
  have hnorm : ContDiffAt ℝ 1 (fun y : Pos => ‖y‖) x := contDiffAt_norm ℝ hx
  have hdiv : ContDiffAt ℝ 1 (fun y : Pos => ‖y‖ / d) x := hnorm.div_const d
  have hcut : ContDiffAt ℝ 1 (fun y : Pos => 1 - χ (‖y‖ / d)) x :=
    contDiffAt_const.sub (hχat.comp x hdiv)
  have he : rieszKernel 2 =ᶠ[𝓝 x] fun y : Pos => (‖y‖ ^ (-(1 + 2 : ℝ))) • y := by
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (norm_pos_iff.mpr hx))] with y hy
    rw [rieszKernel_of_ne_zero (2 : ℝ) (norm_pos_iff.mp hy)]
  have hpow : ContDiffAt ℝ 1 (fun y : Pos => ‖y‖ ^ (-(1 + (2 : ℝ)))) x :=
    hnorm.rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
  have hK : ContDiffAt ℝ 1 (rieszKernel 2) x :=
    (hpow.smul contDiffAt_id).congr_of_eventuallyEq he
  convert hcut.smul hK using 1
  funext y
  rw [regularisedKernel_of_pos hd y]
  rfl

/-- The regularised kernel at `d > 0` is differentiable everywhere. -/
private lemma regularisedKernel_differentiable {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {d : ℝ} (hd : 0 < d) :
    Differentiable ℝ (regularisedKernel 2 χ d) := by
  intro x
  by_cases hx : ‖x‖ < d
  · have he : regularisedKernel 2 χ d =ᶠ[𝓝 x] fun _ => (0 : Pos) := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
      exact regularisedKernel_eq_zero_of_norm_le hχ hd hy.le
    exact ((contDiffAt_const (c := (0 : Pos)) (x := x) (n := 1)).congr_of_eventuallyEq he
      |>.differentiableAt one_ne_zero)
  · have hx0 : x ≠ 0 := by
      intro h
      subst x
      simp at hx
      linarith
    exact (regularisedKernel_contDiffAt hχ hd hx0).differentiableAt one_ne_zero

/-- Global Lipschitz bound for the regularised kernel. -/
theorem exists_regularisedKernel_lipschitz {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {d : ℝ} (hd : 0 ≤ d) :
    ∃ L : NNReal, LipschitzWith L (regularisedKernel 2 χ d) := by
  rcases eq_or_lt_of_le hd with h0 | hpos
  · subst h0
    refine ⟨0, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hzero : regularisedKernel 2 χ 0 = fun _ : Pos => (0 : Pos) := by
      funext z
      exact regularisedKernel_of_nonpos (by norm_num : ¬ (0 : ℝ) < 0) z
    simp [hzero]
  · let A : Set Pos := Metric.closedBall 0 (2 * d) ∩ {x : Pos | d ≤ ‖x‖}
    have hAcompact : IsCompact A :=
      (isCompact_closedBall (0 : Pos) (2 * d)).inter_right
        (isClosed_le continuous_const continuous_norm)
    have hcont : ContinuousOn (fderiv ℝ (regularisedKernel 2 χ d)) A := by
      intro x hx
      have hx0 : x ≠ 0 := by
        have hxle : d ≤ ‖x‖ := hx.2
        exact norm_pos_iff.mp (hpos.trans_le hxle)
      exact ((regularisedKernel_contDiffAt hχ hpos hx0).continuousAt_fderiv
        (by norm_num)).continuousWithinAt
    obtain ⟨C, hC⟩ := hAcompact.exists_bound_of_continuousOn hcont
    let D : ℝ := (2 + (2 : ℝ)) * d ^ (-(1 + (2 : ℝ)))
    let L : ℝ := max 0 (max C D)
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hL : 0 ≤ L := le_max_left _ _
    have hCL : C ≤ L := (le_max_left C D).trans (le_max_right 0 (max C D))
    have hDL : D ≤ L := (le_max_right C D).trans (le_max_right 0 (max C D))
    have hdiff : Differentiable ℝ (regularisedKernel 2 χ d) :=
      regularisedKernel_differentiable hχ hpos
    have hbound : ∀ x : Pos, ‖fderiv ℝ (regularisedKernel 2 χ d) x‖ ≤ L := by
      intro x
      by_cases hx : ‖x‖ < d
      · have he : regularisedKernel 2 χ d =ᶠ[𝓝 x] fun _ => (0 : Pos) := by
          filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
          exact regularisedKernel_eq_zero_of_norm_le hχ hpos hy.le
        rw [he.fderiv_eq]
        simpa using hL
      · by_cases hxout : 2 * d < ‖x‖
        · have hx0 : x ≠ 0 := by
            intro h
            subst x
            simp at hxout
            linarith
          have he : regularisedKernel 2 χ d =ᶠ[𝓝 x] rieszKernel 2 := by
            filter_upwards [continuous_norm.continuousAt.eventually
              (lt_mem_nhds hxout)] with y hy
            exact regularisedKernel_eq_rieszKernel_of_two_mul_le hχ hpos hy.le
          rw [he.fderiv_eq]
          have hxd : d ≤ ‖x‖ := by linarith
          calc
            ‖fderiv ℝ (rieszKernel 2) x‖ ≤ (2 + (2 : ℝ)) * ‖x‖ ^ (-(1 + (2 : ℝ))) :=
              norm_fderiv_rieszKernel_le (by norm_num : (1 : ℝ) < 2) hx0
            _ ≤ D := by
              apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 + (2 : ℝ))
              exact Real.rpow_le_rpow_of_nonpos hpos hxd (by linarith)
            _ ≤ L := hDL
        · have hxA : x ∈ A := by
            refine ⟨?_, le_of_not_gt hx⟩
            simpa [Metric.mem_closedBall, dist_eq_norm] using le_of_not_gt hxout
          exact (hC x hxA).trans hCL
    refine ⟨⟨L, hL⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdiff z) (fun z _ => hbound z) (Set.mem_univ x) (Set.mem_univ y)

/-- Flow package for a Lipschitz kernel: global flow of `regField F`, with
measurability, group law and Lebesgue measure preservation. -/
theorem exists_regField_flow {F : Pos → Pos} {L : NNReal} (hF : LipschitzWith L F)
    (N : ℕ) :
    ∃ S : ℝ → Config N → Config N,
      CoulombCutoff.IsFlow (regField (N := N) F) S ∧
      (∀ t : ℝ, Measurable (S t)) ∧
      (∀ s t : ℝ, ∀ Z : Config N, S (s + t) Z = S s (S t Z)) ∧
      (∀ t : ℝ, MeasurePreserving (S t) (volume : Measure (Config N)) volume) := by
  have hFL : LipschitzWith (max 1 (2 * L)) (regField (N := N) F) :=
    regField_lipschitz hF
  obtain ⟨S, hS⟩ := CoulombCutoff.exists_flow_of_lipschitz hFL
  exact ⟨S, hS,
    fun t => ((CoulombCutoff.continuous_flow hFL hS).comp
      (continuous_const.prodMk continuous_id)).measurable,
    fun s t Z => CoulombCutoff.flow_add hFL hS s t Z,
    fun t => flow_measurePreserving_of_regField hF hS t⟩

/-- Specialised flow package for the regularised Coulomb kernel at `α = 2`. -/
theorem exists_regularisedKernel_flow {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {d : ℝ} (hd : 0 ≤ d) (N : ℕ) :
    ∃ S : ℝ → Config N → Config N,
      CoulombCutoff.IsFlow (regField (N := N) (regularisedKernel 2 χ d)) S ∧
      (∀ t : ℝ, Measurable (S t)) ∧
      (∀ s t : ℝ, ∀ Z : Config N, S (s + t) Z = S s (S t Z)) ∧
      (∀ t : ℝ, MeasurePreserving (S t) (volume : Measure (Config N)) volume) := by
  obtain ⟨L, hL⟩ := exists_regularisedKernel_lipschitz hχ hd
  exact exists_regField_flow hL N

end RieszChaos.ProofsB
