module

public import RieszChaos.ProofsB.Cut.TreeMoment

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Function
open scoped ENNReal BigOperators

private theorem cut_lmarginal_prod {ι X : Type*} [DecidableEq ι] [MeasurableSpace X]
    (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)] (w : ι → X → ℝ≥0∞)
    (hw : ∀ i, Measurable (w i)) (s : Finset ι) (z : ι → X) :
    lmarginal μ s (fun x => ∏ i ∈ s, w i (x i)) z = ∏ i ∈ s, ∫⁻ x, w i x ∂μ i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hwprod : Measurable (fun x : ι → X => ∏ j ∈ insert i s, w j (x j)) :=
      Finset.measurable_fun_prod _ fun j _ => (hw j).comp (measurable_pi_apply j)
    rw [lmarginal_insert' _ hwprod hi, Finset.prod_insert hi]
    have hs (x : ι → X) : (∫⁻ y, ∏ j ∈ insert i s, w j (update x i y j) ∂μ i) =
        (∫⁻ y, w i y ∂μ i) * ∏ j ∈ s, w j (x j) := by
      have hy (y : X) : (∏ j ∈ s, w j (update x i y j)) = ∏ j ∈ s, w j (x j) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := by
          intro h
          subst j
          exact hi hj
        rw [update_of_ne hji]
      simp_rw [Finset.prod_insert hi, update_self, hy, lintegral_mul_const _ (hw i)]
    simp_rw [hs]
    unfold lmarginal at ih ⊢
    rw [← ih, lintegral_const_mul]
    exact (Finset.measurable_fun_prod _ (fun j _ => (hw j).comp (measurable_pi_apply j))).comp
      (measurable_updateFinset (x := z))

theorem cut_lintegral_pi_prod {ι X : Type*} [Fintype ι] [MeasurableSpace X] [Nonempty X]
    (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)] (w : ι → X → ℝ≥0∞)
    (hw : ∀ i, Measurable (w i)) :
    (∫⁻ x, ∏ i, w i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, w i x ∂μ i := by
  classical
  let z : ι → X := fun _ => Classical.choice (inferInstance : Nonempty X)
  rw [lintegral_eq_lmarginal_univ z]
  exact cut_lmarginal_prod μ w hw Finset.univ z

/-- A simultaneous chart exposes the seed and all selected leaf coordinates.
The seed may be a single repeated edge or a triangle, with its velocity
restrictions included in `seed`. Each new coordinate pays its own integral,
and the seed keeps its joint integral under the chart's reference law. -/
theorem cut_joint_tree_moment {Ω S ι X : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace X] [Nonempty X]
    (ν : Measure S) (ρ : ι → Measure X) [∀ i, SigmaFinite (ρ i)]
    {μ : Measure Ω} {Y : Ω → S × (ι → X)} (hY : Measurable Y)
    {C : ℝ≥0∞} (hchart : μ.map Y ≤ C • ν.prod (Measure.pi ρ))
    {F : Ω → ℝ≥0∞} {seed : S → ℝ≥0∞} (hseed : Measurable seed)
    (w : ι → X → ℝ≥0∞) (hw : ∀ i, Measurable (w i))
    (hdom : ∀ᵐ x ∂μ, F x ≤ seed (Y x).1 * ∏ i, w i ((Y x).2 i))
    {B : ℝ≥0∞} (hB : ∫⁻ a, seed a ∂ν ≤ B)
    {M : ι → ℝ≥0∞} (hM : ∀ i, ∫⁻ a, w i a ∂ρ i ≤ M i) :
    ∫⁻ x, F x ∂μ ≤ C * (B * ∏ i, M i) := by
  let g := fun x : ι → X => ∏ i, w i (x i)
  have hg : Measurable g := Finset.measurable_fun_prod _ fun i _ => (hw i).comp (measurable_pi_apply i)
  have hprod : Measurable (fun q : S × (ι → X) => seed q.1 * g q.2) :=
    (hseed.comp measurable_fst).mul (hg.comp measurable_snd)
  calc
    _ ≤ ∫⁻ x, seed (Y x).1 * g (Y x).2 ∂μ := lintegral_mono_ae hdom
    _ = ∫⁻ q, seed q.1 * g q.2 ∂μ.map Y := (lintegral_map hprod hY).symm
    _ ≤ ∫⁻ q, seed q.1 * g q.2 ∂(C • ν.prod (Measure.pi ρ)) := lintegral_mono' hchart le_rfl
    _ = C * ((∫⁻ a, seed a ∂ν) * ∏ i, ∫⁻ a, w i a ∂ρ i) := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_prod_mul hseed.aemeasurable hg.aemeasurable,
        cut_lintegral_pi_prod ρ w hw]
    _ ≤ _ := by
      gcongr
      exact hM _

end RieszChaos.ProofsB
