module

public import RieszChaos.ProofsB.ZeroSub.ZsbTransfer

/-! # Tail of the path norm for varying input measures -/
@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

theorem zsb_norm_tail {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] {μ : ∀ n, Measure (X n)}
    [∀ n, IsProbabilityMeasure (μ n)] {U : ∀ n, X n → E} {Z : Ω → E}
    (H : TendstoInDistribution U atTop Z μ ρ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, μ n {x | M ≤ ‖U n x‖} ≤ δ := by
  let A := fun k : ℕ => {x : E | (k : ℝ) ≤ ‖x‖}
  have hc : ∀ k, IsClosed (A k) := fun _ => isClosed_le continuous_const continuous_norm
  have ha : Antitone A := fun _ _ hij _ h => (Nat.cast_le (α := ℝ) |>.mpr hij).trans h
  have he : (⋂ k, A k) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨k,hk⟩ := exists_nat_gt ‖x‖
    exact hk.not_ge (mem_iInter.mp hx k)
  have ht := tendsto_measure_iInter_atTop (μ := ρ.map Z)
    (fun k => (hc k).measurableSet.nullMeasurableSet) ha ⟨0,measure_ne_top _ _⟩
  rw [he,measure_empty] at ht
  obtain ⟨k,hk,hpos⟩ := ((ht.eventually_lt_const hδ).and (eventually_gt_atTop 0)).exists
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto H.tendsto (hc k)
  change limsup (fun n => (μ n).map (U n) (A k)) atTop ≤ (ρ.map Z) (A k) at hlim
  refine ⟨k, by exact_mod_cast hpos, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hk)] with n hn
  rw [Measure.map_apply_of_aemeasurable (H.forall_aemeasurable n) (hc k).measurableSet] at hn
  exact hn.le

#print axioms zsb_norm_tail

end RieszChaos.ProofsB
