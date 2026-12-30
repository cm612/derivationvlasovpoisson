module

public import RieszChaos.ProofsB.VarSup.ProcessEnvelope
public import RieszChaos.ProofsB.VarSup.ProcessFieldMoment

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

/-- Time-dependent field kernels with a common initial moment bound and
a Lipschitz bound for the moments of their increments. -/
structure VarSupFieldFamily (μ : Measure Phase) (T : ℝ)
    (H : ℝ → Phase → Phase → ℝ) (L : ℝ) : Prop where
  base : VarSupFieldPair μ (H 0) L
  inc : ∀ u ∈ Icc (0 : ℝ) T, ∀ v ∈ Icc (0 : ℝ) T,
    VarSupFieldPair μ (fun x y => H u x y - H v x y) (L * dist u v)
  cont : ∀ x y, ContinuousOn (fun t => H t x y) (Icc 0 T)

/-- The normalized field pair statistic has a measurable envelope on the
whole time interval, with the first-moment decay of the fixed-time bound. -/
theorem varSup_field_envelope {μ : Measure Phase} [IsProbabilityMeasure μ]
    {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    {H : ℝ → Phase → Phase → ℝ} (h : VarSupFieldFamily μ T H L)
    {n : ℕ} (hn : 0 < n) :
    ∃ e : Config n → ℝ≥0∞, Measurable e ∧
      (∫⁻ z, e z ∂productMeasure μ n) ≤
        ENNReal.ofReal (16 * (n : ℝ)^(-(1/14 : ℝ)) * L) +
          ENNReal.ofReal (16 * (n : ℝ)^(-(1/14 : ℝ)) * L * T) ∧
      ∀ z t, t ∈ Icc (0 : ℝ) T →
        ENNReal.ofReal |(n : ℝ)^(-(3/2 : ℝ)) * pairSumFin (H t) z| ≤ e z := by
  let c : ℝ := 16 * (n : ℝ)^(-(1/14 : ℝ)) * L
  let x (t : ℝ) (z : Config n) : ℝ := (n : ℝ)^(-(3/2 : ℝ)) * pairSumFin (H t) z
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hmeas (t : ℝ) (ht : t ∈ Icc 0 T) : Measurable (Function.uncurry (H t)) := by
    have hm : Measurable (fun p : Phase × Phase => H t p.1 p.2 - H 0 p.1 p.2) :=
      (h.inc t ht 0 h0).meas
    have hb : Measurable (fun p : Phase × Phase => H 0 p.1 p.2) := h.base.meas
    have he : (fun p : Phase × Phase => H t p.1 p.2 - H 0 p.1 p.2) +
        (fun p : Phase × Phase => H 0 p.1 p.2) = Function.uncurry (H t) :=
      funext fun p => sub_add_cancel (H t p.1 p.2) (H 0 p.1 p.2)
    rw [← he]
    exact hm.add hb
  refine varSup_process_envelope hT (productMeasure μ n) x ?_ ?_ (K := c) (L := c)
    (by dsimp [c]; positivity) (varSup_field_pair hL h.base hn) ?_
  · intro t ht
    unfold x pairSumFin
    apply measurable_const.mul
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    by_cases hij : i = j
    · simp only [hij, ite_true]
      exact measurable_const
    · simp only [hij, ite_false]
      have hp : Measurable (fun z : Config n => (z i, z j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact (hmeas t ht).comp hp
  · intro z
    unfold x pairSumFin
    apply continuousOn_const.mul
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    by_cases hij : i = j
    · simp only [hij, ite_true]
      exact continuousOn_const
    · simp only [hij, ite_false]
      exact h.cont (z i) (z j)
  · intro u hu v hv
    have hd (z : Config n) : x u z - x v z =
        (n : ℝ)^(-(3/2 : ℝ)) * pairSumFin (fun p q => H u p q - H v p q) z := by
      unfold x pairSumFin
      rw [← mul_sub]
      apply congrArg ((n : ℝ)^(-(3/2 : ℝ)) * ·)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    simp_rw [hd]
    simpa only [c, mul_assoc] using
      (varSup_field_pair (mul_nonneg hL dist_nonneg) (h.inc u hu v hv) hn)

end RieszChaos.ProofsB
