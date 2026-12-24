module
public import RepulsiveChaos.Restart.Variation.Mix
public import RepulsiveChaos.Restart.Defs

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical
open scoped ENNReal

/-- Evaluation of a measurable family of operators at a measurable vector is measurable. -/
theorem measurable_eval_clm {α : Type*} [MeasurableSpace α] {F : α → (Phase →L[ℝ] ℝ)} {v : α → Phase}
    (hF : Measurable F) (hv : Measurable v) : Measurable (fun a => F a (v a)) :=
  (isBoundedBilinearMap_apply.continuous.measurable).comp (hF.prodMk hv)

/-- Joint measurability of `g` gives measurability of `a ↦ g (u a) (v a)`. -/
theorem measurable_uncurry_apply {α : Type*} [MeasurableSpace α] {g : Phase → Phase → Phase →L[ℝ] ℝ}
    {u v : α → Phase} (hg : Measurable (Function.uncurry g)) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => g (u a) (v a)) :=
  hg.comp (hu.prodMk hv)

/-- A condition holding for all members of a finite set of indices is measurable. -/
theorem measurableSet_forall_mem {N : ℕ} (T : Finset (Fin N)) (P : Fin N → Config N → Prop)
    (hP : ∀ j, MeasurableSet {Z : Config N | P j Z}) :
    MeasurableSet {Z : Config N | ∀ j ∈ T, P j Z} := by
  have : {Z : Config N | ∀ j ∈ T, P j Z} = ⋂ j ∈ T, {Z : Config N | P j Z} := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ => hP j

/-- Bounded measurable (not necessarily real-valued) functions on a finite measure are integrable. -/
theorem integrable_of_norm_le' {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {f : α → E} (hf : AEStronglyMeasurable f μ) (K : ℝ)
    (h : ∀ x, ‖f x‖ ≤ K) : Integrable f μ :=
  Integrable.mono' (integrable_const K) hf (ae_of_all _ h)

/-- The gradient Gram kernel is jointly measurable. -/
theorem measurable_gradGram (N : ℕ) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (g : Phase → Phase → Phase →L[ℝ] ℝ) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : Phase × Phase => gradGram N μ g p.1 p.2) := by
  have hn : Measurable (fun q : Phase × Phase => ‖g q.1 q.2‖) := hg.norm
  have hh : Measurable (fun q : (Phase × Phase) × Phase => ‖g q.1.1 q.2‖ * ‖g q.1.2 q.2‖) :=
    (hn.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hn.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hint : Measurable (fun x : Phase × Phase => ∫ w, ‖g x.1 w‖ * ‖g x.2 w‖ ∂μ) :=
    (hh.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  exact measurable_const.mul hint

/-- Measurability of `a ↦ gradGram (u a) (v a)`. -/
theorem measurable_gradGram_apply {α : Type*} [MeasurableSpace α] (N : ℕ) (μ : Measure Phase)
    [IsProbabilityMeasure μ] (g : Phase → Phase → Phase →L[ℝ] ℝ) (hg : Measurable (Function.uncurry g))
    {u v : α → Phase} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => gradGram N μ g (u a) (v a)) := by
  have h := (measurable_gradGram N μ g hg).comp (hu.prodMk hv)
  exact h

/-- (VT5-3) Measurability of the event of `signed_colour_tail`. -/
theorem signed_event_measurable {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (g : Phase → Phase → Phase →L[ℝ] ℝ)
    (hg : Measurable (Function.uncurry g)) (hgb : ∃ M : ℝ, ∀ z z', ‖g z z'‖ ≤ M)
    (I J S : Finset (Fin N)) (c : Config N → Fin N → Phase)
    (hc : Measurable (fun p : Config N × Fin N => c p.1 p.2)) (b1 b2 b3 : ℝ) :
    MeasurableSet {Z : Config N | (∀ j ∈ J ∩ S, |∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)| ≤ b1) ∧
      (∑ i ∈ I ∩ S, ‖c Z i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (Z i) (Z i')) ≤ b2 ∧
      b3 ≤ |∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)|} := by
  have hcoord : ∀ i : Fin N, Measurable (fun Z : Config N => c Z i) :=
    fun i => hc.comp (measurable_id.prodMk measurable_const)
  have hgZ : ∀ i j : Fin N, Measurable (fun Z : Config N => g (Z i) (Z j) (c Z i)) := fun i j =>
    measurable_eval_clm (F := fun Z : Config N => g (Z i) (Z j)) (v := fun Z => c Z i)
      (measurable_uncurry_apply hg (measurable_pi_apply i) (measurable_pi_apply j)) (hcoord i)
  have hS : ∀ j : Fin N, Measurable (fun Z : Config N => ∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)) :=
    fun j => Finset.measurable_sum _ fun i _ => hgZ i j
  have hGG : ∀ i i' : Fin N, Measurable (fun Z : Config N => gradGram N μ g (Z i) (Z i')) := fun i i' =>
    measurable_gradGram_apply N μ g hg (measurable_pi_apply i) (measurable_pi_apply i')
  have hA : MeasurableSet {Z : Config N | ∀ j ∈ J ∩ S, |∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)| ≤ b1} :=
    measurableSet_forall_mem (J ∩ S) (fun j Z => |∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)| ≤ b1)
      (fun j => measurableSet_le (continuous_abs.measurable.comp (hS j)) measurable_const)
  have hB : MeasurableSet {Z : Config N | (∑ i ∈ I ∩ S, ‖c Z i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (Z i) (Z i')) ≤ b2} := by
    have hf : Measurable (fun Z : Config N => ∑ i ∈ I ∩ S, ‖c Z i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (Z i) (Z i')) :=
      Finset.measurable_sum _ fun i _ => ((hcoord i).norm.pow_const 2).mul
        (Finset.measurable_sum _ fun i' _ => hGG i i')
    exact measurableSet_le hf measurable_const
  have hC : MeasurableSet {Z : Config N | b3 ≤ |∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)|} := by
    have hf : Measurable (fun Z : Config N => ∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, g (Z i) (Z j) (c Z i)) :=
      Finset.measurable_sum _ fun j _ => hS j
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp hf)
  rw [Set.ofPred_and, Set.ofPred_and]
  exact hA.inter (hB.inter hC)

end RepulsiveChaos
