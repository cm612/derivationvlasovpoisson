module

public import RieszChaos.ProofsB.Mid.MidDifferentiateMean

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000

/-- Row cost of centering a derivative under the launch law. Both
row orientations have at most twice the uncentered first-row bound;
the column bound does not require a uniform-in-phase pointwise
smallness estimate. -/
theorem mid_center_derivative_rows {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (D : X→X→(Pos→L[ℝ] Pos))
    (hDm : Measurable (Function.uncurry D))
    {B M : ℝ} (hB : 0≤B) (hM : 0≤M) (hDb : ∀ x y,‖D x y‖≤B)
    (hRow : ∀ x,∫ y,‖D x y‖ ∂μ≤M)
    (hCol : ∀ y,∫ x,‖D x y‖ ∂μ≤M) :
    let E (x y : X) := D x y-(∫ w,D x w ∂μ)
    (∀ x,Integrable (fun y=>‖E x y‖) μ ∧ ∫ y,‖E x y‖ ∂μ≤2*M) ∧
    (∀ y,Integrable (fun x=>‖E x y‖) μ ∧ ∫ x,‖E x y‖ ∂μ≤2*M) := by
  intro E
  let m (x : X) := ∫ w,D x w ∂μ
  have hDrow (x : X) : Integrable (D x) μ :=
    (integrable_const B).mono' ((hDm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) (ae_of_all _ (hDb x))
  have hDcol (y : X) : Integrable (fun x=>D x y) μ :=
    (integrable_const B).mono' ((hDm.comp (measurable_id.prodMk (measurable_const (a:=y)))).aestronglyMeasurable)
      (ae_of_all _ (fun x=>hDb x y))
  have hm (x : X) : ‖m x‖≤M := (norm_integral_le_integral_norm _).trans (hRow x)
  have hmm : Measurable m := hDm.stronglyMeasurable.integral_prod_right'.measurable
  have hmI : Integrable m μ := (integrable_const M).mono' hmm.aestronglyMeasurable (ae_of_all _ hm)
  have hE (x y : X) : ‖E x y‖≤‖D x y‖+M := (norm_sub_le _ _).trans (add_le_add le_rfl (hm x))
  refine ⟨?_,?_⟩
  · intro x
    have hI := (hDrow x).sub (integrable_const (m x))
    have hcomp : Integrable (fun y=>‖D x y‖+M) μ := (hDrow x).norm.add (integrable_const _)
    refine ⟨hI.norm,?_⟩
    have H := integral_mono hI.norm hcomp (hE x)
    rw [integral_add (hDrow x).norm (integrable_const _),integral_const] at H
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at H
    exact H.trans (by linarith [hRow x])
  · intro y
    have hI := (hDcol y).sub hmI
    have hcomp : Integrable (fun x=>‖D x y‖+M) μ := (hDcol y).norm.add (integrable_const _)
    refine ⟨hI.norm,?_⟩
    have H := integral_mono hI.norm hcomp (fun x=>hE x y)
    rw [integral_add (hDcol y).norm (integrable_const _),integral_const] at H
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at H
    exact H.trans (by linarith [hCol y])

end RieszChaos.ProofsB
