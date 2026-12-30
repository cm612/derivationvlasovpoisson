module

public import Mathlib.MeasureTheory.Integral.Marginal

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Function
open scoped ENNReal

/-- An oriented edge attaches a leaf to its parent. Its kernel takes the
parent state first, and `mass` bounds the integral in the leaf state. -/
structure CutTreeEdge (ι X : Type*) where
  leaf : ι
  parent : ι
  weight : X → X → ℝ≥0∞
  mass : ℝ≥0∞

/-- The first edge is removable, and the remaining edges are in the same
order. The seed may depend jointly on all vertices that survive. -/
def cut_leaf_order {ι X : Type*} (seed : (ι → X) → ℝ≥0∞) [DecidableEq ι] :
    List (CutTreeEdge ι X) → Prop
  | [] => True
  | e :: es => e.leaf ≠ e.parent ∧
      (∀ b ∈ es, e.leaf ≠ b.leaf ∧ e.leaf ≠ b.parent) ∧
      (∀ z x, seed (update z e.leaf x) = seed z) ∧ cut_leaf_order seed es

private theorem cut_lintegral_remove_leaf {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]
    (e : CutTreeEdge ι X) {g : (ι → X) → ℝ≥0∞}
    (hne : e.leaf ≠ e.parent) (hw : Measurable (uncurry e.weight))
    (hg : Measurable g) (hkeep : ∀ z x, g (update z e.leaf x) = g z)
    (hmass : ∀ x, ∫⁻ y, e.weight x y ∂μ ≤ e.mass) :
    ∫⁻ z, e.weight (z e.parent) (z e.leaf) * g z ∂Measure.pi (fun _ : ι => μ) ≤
      e.mass * ∫⁻ z, g z ∂Measure.pi (fun _ : ι => μ) := by
  let ν := fun _ : ι => μ
  let F := fun z : ι → X => e.weight (z e.parent) (z e.leaf) * g z
  have he : Measurable (fun z : ι → X => e.weight (z e.parent) (z e.leaf)) :=
    show Measurable (uncurry e.weight ∘ fun z : ι → X => (z e.parent, z e.leaf)) from
      hw.comp ((measurable_pi_apply e.parent).prodMk (measurable_pi_apply e.leaf))
  have hF : Measurable F := he.mul hg
  have hslice (z : ι → X) : (∫⁻ x, F (update z e.leaf x) ∂μ) ≤ e.mass * g z := by
    simp only [F, update_self, update_of_ne hne.symm, hkeep]
    rw [lintegral_mul_const _ (show Measurable (e.weight (z e.parent)) from
      hw.comp (measurable_const.prodMk measurable_id))]
    gcongr
    exact hmass _
  let z : ι → X := fun _ => Classical.choice (inferInstance : Nonempty X)
  calc
    (∫⁻ w, F w ∂Measure.pi ν) =
        lmarginal ν (Finset.univ.erase e.leaf) (fun w => ∫⁻ x, F (update w e.leaf x) ∂μ) z := by
      rw [lintegral_eq_lmarginal_univ z, lmarginal_erase' F hF (Finset.mem_univ e.leaf)]
    _ ≤ lmarginal ν (Finset.univ.erase e.leaf) (fun w => e.mass * g w) z :=
      lmarginal_mono hslice z
    _ = ∫⁻ w, e.mass * g w ∂Measure.pi ν := by
      have hmg : Measurable (fun w => e.mass * g w) := measurable_const.mul hg
      rw [lintegral_eq_lmarginal_univ z,
        lmarginal_erase' (fun w => e.mass * g w) hmg (Finset.mem_univ e.leaf)]
      simp only [hkeep, lintegral_const, measure_univ, mul_one]
    _ = _ := lintegral_const_mul _ hg

/-- Integrate a list of leaves while keeping the joint kernel on the
remaining vertices. Each leaf contributes exactly its conditional mass. -/
theorem cut_tree_moment {ι X : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace X] [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]
    {seed : (ι → X) → ℝ≥0∞} (hseed : Measurable seed)
    (es : List (CutTreeEdge ι X)) (horder : cut_leaf_order seed es)
    (hw : ∀ e ∈ es, Measurable (uncurry e.weight))
    (hmass : ∀ e ∈ es, ∀ x, ∫⁻ y, e.weight x y ∂μ ≤ e.mass) :
    ∫⁻ z, (es.map (fun e => e.weight (z e.parent) (z e.leaf))).prod * seed z
        ∂Measure.pi (fun _ : ι => μ) ≤
      (es.map CutTreeEdge.mass).prod * ∫⁻ z, seed z ∂Measure.pi (fun _ : ι => μ) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    obtain ⟨hne, hleaf, hkeep, htail⟩ := horder
    have hw' b hb := hw b (List.mem_cons_of_mem e hb)
    have hm' b hb := hmass b (List.mem_cons_of_mem e hb)
    let g := fun z : ι → X => (es.map (fun b => b.weight (z b.parent) (z b.leaf))).prod * seed z
    have hg : Measurable g := by
      apply Measurable.mul _ hseed
      clear hleaf htail ih hkeep hm' hmass hw
      induction es with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons, List.prod_cons]
        exact ((hw' b List.mem_cons_self).comp ((measurable_pi_apply b.parent).prodMk
          (measurable_pi_apply b.leaf))).mul (ih fun c hc => hw' c (List.mem_cons_of_mem b hc))
    have hgkeep (z : ι → X) (x : X) : g (update z e.leaf x) = g z := by
      dsimp [g]
      rw [hkeep]
      congr 1
      congr 1
      apply List.map_congr_left
      intro b hb
      rw [update_of_ne (hleaf b hb).2.symm, update_of_ne (hleaf b hb).1.symm]
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    refine (cut_lintegral_remove_leaf μ e hne (hw e List.mem_cons_self) hg hgkeep
      (hmass e List.mem_cons_self)).trans ?_
    gcongr
    exact ih htail hw' hm'

end RieszChaos.ProofsB
