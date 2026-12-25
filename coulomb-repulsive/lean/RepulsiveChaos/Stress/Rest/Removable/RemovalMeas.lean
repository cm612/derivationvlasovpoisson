module
public import RepulsiveChaos.Stress.Rest.Removable.RemovalSum

/-! # Removable work: measurability and integrability helpers (blueprint `R5`).

Sums over the present set `m t` are written as sums over all labels with indicators of the presence sets
`{t ∈ [0,T] | i ∈ m t}`, which are measurable by `GrowingList`. The velocity gradient of the nominal majorant
is a finite sum of indicators of `Iio (removal α)` times continuous functions. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- A sum over a finset is the sum over all labels with the membership indicator. -/
theorem sum_mem_eq_ite {ι E : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid E] (s : Finset ι)
    (g : ι → E) : ∑ i ∈ s, g i = ∑ i, if i ∈ s then g i else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- Strong measurability of a sum over the present set. -/
theorem presence_sum_aesm {n : ℕ} {p : StressParams} {m : ℝ → Finset (Fin n)} (hm : GrowingList p m)
    {E : Type*} [NormedAddCommGroup E] (f : Fin n → ℝ → E)
    (hf : ∀ i, AEStronglyMeasurable (f i) (volume.restrict (Icc 0 p.T))) :
    AEStronglyMeasurable (fun t => ∑ i ∈ m t, f i t) (volume.restrict (Icc 0 p.T)) := by
  have hA : AEStronglyMeasurable
      (∑ i : Fin n, ({t | t ∈ Icc 0 p.T ∧ i ∈ m t} : Set ℝ).indicator (f i))
      (volume.restrict (Icc 0 p.T)) :=
    Finset.aestronglyMeasurable_sum _ (fun i _ => (hf i).indicator (hm.2 i))
  refine hA.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_setOf_eq, ht, true_and]
  exact (sum_mem_eq_ite (m t) (fun i => f i t)).symm

/-- Integrability of a sum over the present set. -/
theorem presence_sum_integrableOn {n : ℕ} {p : StressParams} {m : ℝ → Finset (Fin n)} (hm : GrowingList p m)
    (f : Fin n → ℝ → ℝ) (hf : ∀ i, IntegrableOn (f i) (Icc 0 p.T)) :
    IntegrableOn (fun t => ∑ i ∈ m t, f i t) (Icc 0 p.T) := by
  have hA : IntegrableOn (fun t => ∑ i : Fin n, ({t | t ∈ Icc 0 p.T ∧ i ∈ m t} : Set ℝ).indicator (f i) t)
      (Icc 0 p.T) :=
    integrable_finsetSum _ (fun i _ => (hf i).indicator (hm.2 i))
  refine hA.congr_fun ?_ measurableSet_Icc
  intro t ht
  simp only [Set.indicator_apply, Set.mem_setOf_eq, ht, true_and]
  exact (sum_mem_eq_ite (m t) (fun i => f i t)).symm

/-- Integrability of a double sum over pairs of the present set with `i < j`. -/
theorem presence_pair_integrableOn {n : ℕ} {p : StressParams} {m : ℝ → Finset (Fin n)} (hm : GrowingList p m)
    (x : Fin n → Fin n → ℝ → ℝ) (hx : ∀ i j, i < j → IntegrableOn (x i j) (Icc 0 p.T)) :
    IntegrableOn (fun t => ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), x i j t) (Icc 0 p.T) := by
  have hA : IntegrableOn (fun t => ∑ i : Fin n, ∑ j : Fin n,
      ({t | t ∈ Icc 0 p.T ∧ i ∈ m t} ∩ {t | t ∈ Icc 0 p.T ∧ j ∈ m t}).indicator
        (fun s => if i < j then x i j s else 0) t) (Icc 0 p.T) := by
    refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => ?_))
    refine IntegrableOn.indicator ?_ ((hm.2 i).inter (hm.2 j))
    by_cases hij : i < j
    · simp only [hij, ite_true]
      exact hx i j hij
    · simp only [hij, ite_false]
      exact integrableOn_const
  refine hA.congr_fun ?_ measurableSet_Icc
  intro t ht
  simp only [Finset.sum_filter, Set.indicator_apply, Set.mem_inter_iff, Set.mem_setOf_eq, ht, true_and]
  simp only [sum_mem_eq_ite (m t)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ m t
  · simp only [hi, true_and, ite_true]
  · simp [hi]

/-- The nominal majorant of one bump, as a function of time and phase. -/
noncomputable def nomBumpFn (Tn : ℝ) (c : Phase) (tz : ℝ × Phase) : ℝ :=
  positiveBump (freeCoordinate Tn tz.1 tz.2 - c)

theorem nomBumpFn_contDiff (Tn : ℝ) (c : Phase) : ContDiff ℝ 1 (nomBumpFn Tn c) := by
  have hfc : ContDiff ℝ 1 (fun tz : ℝ × Phase => freeCoordinate Tn tz.1 tz.2 - c) := by
    unfold freeCoordinate
    fun_prop
  exact (positiveBump_contDiff.of_le (by norm_num)).comp hfc

/-- Pairing of the velocity gradient of one bump with a vector. -/
theorem bump_inner_eq (Tn t : ℝ) (c : Phase) (z : Phase) (e : Pos) :
    inner ℝ (velGrad (nomBumpFn Tn c) t z) e =
      fderiv ℝ (fun u : Pos => positiveBump (freeCoordinate Tn t (z.1, u) - c)) z.2 e :=
  inner_gradient_left

/-- The velocity gradient of the nominal majorant is the indicator-weighted sum of the bump gradients. -/
theorem velGrad_nominal_eq (Tn t : ℝ) (b : RemovableBumps) (z : Phase) :
    velGrad (nominalRemovableMajorant Tn b) t z =
      ∑ α, if t < b.removal α then velGrad (nomBumpFn Tn (b.center α)) t z else 0 := by
  apply ext_inner_left (𝕜 := ℝ)
  intro v
  rw [real_inner_comm (velGrad (nominalRemovableMajorant Tn b) t z) v, nominal_inner_eq, inner_sum]
  refine Finset.sum_congr rfl (fun α _ => ?_)
  by_cases h : t < b.removal α
  · simp only [h, ite_true]
    rw [real_inner_comm, bump_inner_eq]
  · simp only [h, ite_false, inner_zero_right]

/-- Strong measurability of the velocity gradient of the nominal majorant along a path that is continuous on `S`. -/
theorem velGrad_nominal_aesm (Tn : ℝ) (b : RemovableBumps) {S : Set ℝ} (hS : MeasurableSet S)
    {z : ℝ → Phase} (hz : ContinuousOn z S) :
    AEStronglyMeasurable (fun t => velGrad (nominalRemovableMajorant Tn b) t (z t)) (volume.restrict S) := by
  have hcont : ∀ α : Fin b.m, ContinuousOn (fun s => velGrad (nomBumpFn Tn (b.center α)) s (z s)) S := by
    intro α
    have h1 := velGrad_continuous (nomBumpFn Tn (b.center α)) (nomBumpFn_contDiff Tn (b.center α))
    have h2 : ContinuousOn (fun s : ℝ => ((s, z s) : ℝ × Phase)) S := continuousOn_id.prodMk hz
    have h3 := h1.continuousOn.comp h2 (mapsTo_univ _ _)
    exact h3
  have heq : (fun t => velGrad (nominalRemovableMajorant Tn b) t (z t)) =
      ∑ α, (Iio (b.removal α)).indicator (fun s => velGrad (nomBumpFn Tn (b.center α)) s (z s)) := by
    funext t
    rw [Finset.sum_apply, velGrad_nominal_eq]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    simp only [Set.indicator_apply, Set.mem_Iio]
  rw [heq]
  exact Finset.aestronglyMeasurable_sum _ (fun α _ => ((hcont α).aestronglyMeasurable hS).indicator measurableSet_Iio)

end RepulsiveChaos
end
