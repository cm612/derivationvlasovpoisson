module

public import RieszChaos.ProofsB.VarSup.CycleFinite

/-! # The Hilbert–Schmidt estimate from two-edge control

We first bound the integral of the extended nonnegative square. This
ensures that taking the real value of the convolution loses no mass.
-/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function Set
open scoped ENNReal

variable {X : Type} [MeasurableSpace X]

noncomputable def varSupSquare (μ : Measure X) (P : X → X → ℝ≥0∞) (x z : X) :=
  ∫⁻ y, P x y * P y z ∂μ

theorem varSupSquare_meas (μ : Measure X) [SFinite μ] {P : X → X → ℝ≥0∞}
    (hp : Measurable (uncurry P)) : Measurable (uncurry (varSupSquare μ P)) := by
  have hm : Measurable (fun p : (X × X) × X => P p.1.1 p.2 * P p.2 p.1.2) :=
    (hp.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hp.comp (measurable_snd.prodMk measurable_fst.snd))
  exact hm.lintegral_prod_right'

theorem varSupSquare_integral (μ : Measure X) [SFinite μ] {P : X → X → ℝ≥0∞}
    (hp : Measurable (uncurry P)) (hs : ∀ x y, P x y = P y x) :
    (∫⁻ q : X × X, varSupSquare μ P q.1 q.2 ^ 2 ∂μ.prod μ) = varSupCycle μ P P P P := by
  rw [varSupCycle_split μ P P P P hp hp hp hp]
  refine lintegral_congr fun q => ?_
  rw [sq]
  refine congrArg (fun r => varSupSquare μ P q.1 q.2 * r) ?_
  exact lintegral_congr fun y => by rw [hs q.1 y, hs y q.2, mul_comm]

theorem varSupSquare_HS {μ : Measure X} [IsProbabilityMeasure μ]
    {K : ℝ → X → X → ℝ≥0∞} {α T : ℝ} {R : ℝ≥0∞} (h : VarSupRows μ K α T R)
    (hα : 2 < α ∧ α < 3) (hT : 0 < T) (hR : R < ⊤) :
    let Q := varSupSquare μ (varSupP K T)
    (∫⁻ p : X × X, Q p.1 p.2 ^ 2 ∂μ.prod μ) < ⊤ ∧
      IsHilbertSchmidtKernel μ (fun x z => (Q x z).toReal) := by
  intro Q
  have hp : Measurable (uncurry (varSupP K T)) :=
    varSupKernel_integral_meas (volume.restrict (Icc 0 T)) K h.meas
  have hs (x y : X) : varSupP K T x y = varSupP K T y x :=
    lintegral_congr fun s => h.symm s x y
  have hfin := (varSupSquare_integral μ hp hs).trans_lt (varSupCycle_finite h hα hT hR)
  have hm : Measurable (uncurry Q) := varSupSquare_meas μ hp
  refine ⟨hfin,(memLp_two_iff_integrable_sq hm.ennreal_toReal.aestronglyMeasurable).mpr ?_⟩
  have hi := integrable_toReal_of_lintegral_ne_top (μ:=μ.prod μ) (hm.pow_const 2).aemeasurable hfin.ne
  simpa only [ENNReal.toReal_pow] using hi

end RieszChaos.ProofsB
