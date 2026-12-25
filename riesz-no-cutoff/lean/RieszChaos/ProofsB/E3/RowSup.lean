module

public import RieszChaos.ProofsB.E3.TimeRow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.SoftGrad

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- The row `L²` supremum over a countable dense set of first phase points. -/
noncomputable def rowSupD (μ : Measure Phase) (Q : Phase → Phase → ℝ) : ℝ :=
  sSup (Set.range fun n : ℕ => rowL2 μ Q (TopologicalSpace.denseSeq Phase n))

lemma rowSupD_range_nonempty (μ : Measure Phase) (Q : Phase → Phase → ℝ) :
    (Set.range fun n : ℕ => rowL2 μ Q (TopologicalSpace.denseSeq Phase n)).Nonempty :=
  ⟨rowL2 μ Q (TopologicalSpace.denseSeq Phase 0), ⟨0, rfl⟩⟩

lemma rowSupD_nonneg (μ : Measure Phase) (Q : Phase → Phase → ℝ)
    (hbdd : BddAbove (Set.range fun n : ℕ => rowL2 μ Q (TopologicalSpace.denseSeq Phase n))) :
    0 ≤ rowSupD μ Q := by
  refine le_trans (Real.sqrt_nonneg (∫ z' : Phase, (Q (TopologicalSpace.denseSeq Phase 0) z') ^ 2 ∂μ)) ?_
  exact le_csSup hbdd ⟨0, rfl⟩

lemma rowSupD_le {μ : Measure Phase} {Q : Phase → Phase → ℝ} {M : ℝ}
    (h : ∀ z : Phase, rowL2 μ Q z ≤ M) : rowSupD μ Q ≤ M := by
  refine csSup_le (rowSupD_range_nonempty μ Q) ?_
  rintro _ ⟨n, rfl⟩
  exact h (TopologicalSpace.denseSeq Phase n)

lemma rowL2_le_rowSupD {μ : Measure Phase} {Q : Phase → Phase → ℝ}
    (hbdd : BddAbove (Set.range fun n : ℕ => rowL2 μ Q (TopologicalSpace.denseSeq Phase n)))
    (hcont : Continuous (fun z : Phase => rowL2 μ Q z)) (z : Phase) :
    rowL2 μ Q z ≤ rowSupD μ Q := by
  have hclosed : IsClosed {z : Phase | rowL2 μ Q z ≤ rowSupD μ Q} :=
    isClosed_le hcont continuous_const
  have hrange : Set.range (TopologicalSpace.denseSeq Phase) ⊆
      {z : Phase | rowL2 μ Q z ≤ rowSupD μ Q} := by
    rintro z ⟨n, rfl⟩
    exact le_csSup hbdd ⟨n, rfl⟩
  have hsub : closure (Set.range (TopologicalSpace.denseSeq Phase)) ⊆
      {z : Phase | rowL2 μ Q z ≤ rowSupD μ Q} := closure_minimal hrange hclosed
  have huniv : (Set.univ : Set Phase) ⊆ {z : Phase | rowL2 μ Q z ≤ rowSupD μ Q} := by
    have hd := TopologicalSpace.denseRange_denseSeq Phase
    have hcl : closure (Set.range (TopologicalSpace.denseSeq Phase)) = Set.univ :=
      denseRange_iff_closure_range.mp hd
    rwa [hcl] at hsub
  exact huniv (mem_univ z)

lemma continuous_rowL2_of_continuous_bounded {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} {B : ℝ}
    (hQc : Continuous fun p : Phase × Phase => Q p.1 p.2)
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ B) :
    Continuous (fun z : Phase => rowL2 μ Q z) := by
  have hinner_cont : Continuous (fun z : Phase => ∫ z' : Phase, (Q z z') ^ 2 ∂μ) := by
    refine continuous_of_dominated (μ := μ) (F := fun z z' => (Q z z') ^ 2)
      (bound := fun _ => B ^ 2) ?_ ?_ (integrable_const (B ^ 2)) ?_
    · intro z
      have hcont : Continuous (fun z' : Phase => Q z z') :=
        hQc.comp (continuous_const.prodMk continuous_id)
      exact (hcont.pow 2).aestronglyMeasurable
    · intro z
      filter_upwards with z'
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hQb z z') 2
    · filter_upwards with z'
      have hcont : Continuous (fun z : Phase => Q z z') :=
        hQc.comp (continuous_id.prodMk continuous_const)
      exact hcont.pow 2
  have hsqrt := hinner_cont.sqrt
  simpa [rowL2] using hsqrt

lemma rowL2_continuousOn_of_joint_param {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : ℝ → Phase → Phase → ℝ} {a b : ℝ} (z : Phase) {B : ℝ}
    (hQc : ContinuousOn (fun p : ℝ × (Phase × Phase) => Q p.1 p.2.1 p.2.2)
      ((Set.Icc a b) ×ˢ (Set.univ : Set (Phase × Phase))))
    (hQb : ∀ r ∈ Set.Icc a b, ∀ z z' : Phase, |Q r z z'| ≤ B) :
    ContinuousOn (fun r : ℝ => rowL2 μ (Q r) z) (Set.Icc a b) := by
  have hinner_cont : ContinuousOn (fun r : ℝ => ∫ z' : Phase, (Q r z z') ^ 2 ∂μ)
      (Set.Icc a b) := by
    refine continuousOn_of_dominated (μ := μ) (bound := fun _ => B ^ 2) ?_ ?_ ?_ ?_
    · intro r hr
      have hslice : ContinuousOn (fun z' : Phase => Q r z z') Set.univ := by
        have hmap : Set.MapsTo (fun z' : Phase => ((r, (z, z')) : ℝ × (Phase × Phase)))
            Set.univ ((Set.Icc a b) ×ˢ (Set.univ : Set (Phase × Phase))) :=
          fun z' _ => ⟨hr, mem_univ _⟩
        have hmapfn : Continuous (fun z' : Phase => ((r, (z, z')) : ℝ × (Phase × Phase))) :=
          (continuous_const (y := r)).prodMk ((continuous_const (y := z)).prodMk continuous_id)
        have hc := hQc.comp hmapfn.continuousOn hmap
        simpa [Function.comp_def] using hc
      exact (continuousOn_univ.mp hslice).pow 2 |>.aestronglyMeasurable
    · intro r hr
      filter_upwards with z'
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hQb r hr z z') 2
    · exact integrable_const (B ^ 2)
    · filter_upwards with z'
      have hmap : Set.MapsTo (fun r : ℝ => ((r, (z, z')) : ℝ × (Phase × Phase)))
          (Set.Icc a b) ((Set.Icc a b) ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun r hr => ⟨hr, mem_univ _⟩
      have hmapfn : Continuous (fun r : ℝ => ((r, (z, z')) : ℝ × (Phase × Phase))) :=
        (continuous_id (X := ℝ)).prodMk (continuous_const (y := (z, z')))
      have hc := hQc.comp hmapfn.continuousOn hmap
      have hc' : ContinuousOn (fun r : ℝ => Q r z z') (Set.Icc a b) := by
        simpa [Function.comp_def] using hc
      exact hc'.pow 2
  have hsqrt := hinner_cont.sqrt
  simpa [rowL2] using hsqrt

end RieszChaos.ProofsB.SoftGrad
