module
public import RepulsiveChaos.Fast.Metric.Support
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal NNReal Classical Topology

noncomputable def softmaxWeight {d : ℕ} (φ : Space d → ℝ) (center : Space d) (R u : ℝ)
    (z ξ : Space d) : ℝ :=
  Real.exp ((inner ℝ ξ z-supportingCost φ center ξ R)/u)

noncomputable def softmaxZ {d : ℕ} (φ : Space d → ℝ) (center : Space d) (R u : ℝ)
    (z : Space d) : ℝ :=
  ∫ ξ in Metric.closedBall (0:Space d) 1, softmaxWeight φ center R u z ξ

noncomputable def softmaxMean {d : ℕ} (φ : Space d → ℝ) (center : Space d) (R u : ℝ)
    (z h : Space d) : ℝ :=
  (∫ ξ in Metric.closedBall (0:Space d) 1, inner ℝ ξ h*softmaxWeight φ center R u z ξ)/
    softmaxZ φ center R u z

noncomputable def softmaxVar {d : ℕ} (φ : Space d → ℝ) (center : Space d) (R u : ℝ)
    (z h : Space d) : ℝ :=
  (∫ ξ in Metric.closedBall (0:Space d) 1, (inner ℝ ξ h)^2*softmaxWeight φ center R u z ξ)/
    softmaxZ φ center R u z - softmaxMean φ center R u z h^2

def levelSet {d : ℕ} (φ : Space d → ℝ) (center z : Space d) (R s : ℝ) : Set (Space d) :=
  {ξ | ξ ∈ Metric.closedBall (0:Space d) 1 ∧ supportGap φ center ξ z R ≤ s}

theorem softmax_weight_facts {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z : Space d) :
    Continuous (softmaxWeight φ center R u z) ∧
    IntegrableOn (softmaxWeight φ center R u z) (Metric.closedBall (0:Space d) 1) ∧
    0 < softmaxZ φ center R u z := by
  have hc : Continuous (softmaxWeight φ center R u z) := by
    unfold softmaxWeight
    exact Real.continuous_exp.comp (((continuous_id.inner (𝕜:=ℝ) (continuous_const (y:=z))).sub
      (supportingCost_convex_lipschitz hφ center hR.le).2.continuous).div_const u)
  have hi := hc.continuousOn.integrableOn_compact (μ:=volume) (isCompact_closedBall (0:Space d) 1)
  refine ⟨hc,hi,?_⟩
  unfold softmaxZ
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall (fun ξ => (Real.exp_pos _).le)) hi).2
  have hs : Function.support (softmaxWeight φ center R u z) = univ := by
    ext ξ
    simp [softmaxWeight,Real.exp_ne_zero]
  change 0 < volume (Function.support (softmaxWeight φ center R u z) ∩ Metric.closedBall (0:Space d) 1)
  rw [hs,univ_inter]
  exact Metric.measure_closedBall_pos volume _ zero_lt_one

/-- Put the part depending only on ξ in a finite measure on the unit ball.
The remaining parametric integrand is jointly smooth. -/
noncomputable def softmaxDensity {d : ℕ} (φ : Space d → ℝ) (center : Space d) (R u : ℝ)
    (ξ : Space d) : ℝ≥0 :=
  (Real.exp (-supportingCost φ center ξ R/u)).toNNReal

noncomputable def softmaxMeasure {d : ℕ} (φ : Space d → ℝ) (center : Space d) (R u : ℝ) :
    Measure (Space d) := volume.withDensity (fun ξ => (softmaxDensity φ center R u ξ : ℝ≥0∞))

theorem softmaxDensity_continuous {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) (R u : ℝ) (hR : 0 < R) :
    Continuous (softmaxDensity φ center R u) := by
  unfold softmaxDensity
  exact continuous_real_toNNReal.comp (Real.continuous_exp.comp ((supportingCost_convex_lipschitz hφ center hR.le).2.continuous.neg.div_const u))

theorem softmaxMeasure_finite_ball {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) (R u : ℝ) (hR : 0 < R) :
    softmaxMeasure φ center R u (Metric.closedBall (0:Space d) 1) ≠ ⊤ := by
  have h := Real.continuous_exp.comp ((supportingCost_convex_lipschitz hφ center hR.le).2.continuous.neg.div_const u)
  have hi : IntegrableOn (fun ξ => Real.exp (-supportingCost φ center ξ R/u)) (Metric.closedBall (0:Space d) 1) :=
    h.continuousOn.integrableOn_compact (μ:=volume) (isCompact_closedBall (0:Space d) 1)
  unfold softmaxMeasure
  rw [MeasureTheory.withDensity_apply _ measurableSet_closedBall]
  have he (ξ : Space d) : (softmaxDensity φ center R u ξ : ℝ≥0∞) =
      ENNReal.ofReal (Real.exp (-supportingCost φ center ξ R/u)) := rfl
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun ξ => (Real.exp_pos _).le))]
  exact ENNReal.ofReal_ne_top

noncomputable def softmaxExp {d : ℕ} (u : ℝ) (z ξ : Space d) : ℝ :=
  Real.exp (inner ℝ ξ z/u)

theorem softmaxExp_contDiff {d : ℕ} (u : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Space d × Space d => softmaxExp u q.1 q.2) := by
  unfold softmaxExp
  have h₁ : ContDiff ℝ (⊤ : ℕ∞) (fun q : Space d × Space d => q.1) := contDiff_fst
  have h₂ : ContDiff ℝ (⊤ : ℕ∞) (fun q : Space d × Space d => q.2) := contDiff_snd
  exact ((h₂.inner (𝕜:=ℝ) h₁).div_const u).exp

theorem softmaxZ_weighted {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) (R u : ℝ) (hR : 0 < R) (z : Space d) :
    softmaxZ φ center R u z =
      ∫ ξ in Metric.closedBall (0:Space d) 1, softmaxExp u z ξ ∂softmaxMeasure φ center R u := by
  unfold softmaxZ softmaxMeasure
  rw [MeasureTheory.restrict_withDensity measurableSet_closedBall,
    integral_withDensity_eq_integral_smul (softmaxDensity_continuous hφ center R u hR).measurable]
  apply integral_congr_ae
  filter_upwards with ξ
  unfold softmaxWeight softmaxExp softmaxDensity
  rw [NNReal.smul_def,Real.coe_toNNReal _ (Real.exp_pos _).le,smul_eq_mul,← Real.exp_add]
  congr 1
  ring

theorem softmaxZ_contDiff {d : ℕ} {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) (R u : ℝ) (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (softmaxZ φ center R u) := by
  have he : softmaxZ φ center R u =
      fun z => ∫ ξ in Metric.closedBall (0:Space d) 1, softmaxExp u z ξ ∂softmaxMeasure φ center R u := by
    funext z
    exact softmaxZ_weighted hφ center R u hR z
  rw [he]
  exact (softmaxExp_contDiff (d:=d) u).parametric_integral
    (isCompact_closedBall _ _) Subset.rfl (softmaxMeasure_finite_ball hφ center R u hR)

theorem softmax_contDiff {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) :
    ContDiff ℝ (⊤ : ℕ∞) (softmaxTest φ center R u) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun z => u*Real.log (softmaxZ φ center R u z))
  exact contDiff_const.mul ((softmaxZ_contDiff hφ center R u hR).log
    (fun z => (softmax_weight_facts hd hφ center hR hu z).2.2.ne'))

end RepulsiveChaos
