module

public import RieszChaos.ProofsB.E3.CanonFacts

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
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Kernel of `T_u^* Q_u`: `(z,z') ↦ ∫ K_u(w,z) Q_u(w,z') dμ(w)`. -/
noncomputable def adjCompKernel (μ : Measure Phase) (K Q : ℝ → Phase → Phase → ℝ)
    (u : ℝ) (z z' : Phase) : ℝ :=
  ∫ w : Phase, K u w z * Q u w z' ∂μ

/-- Kernel of `Q_u T_u`: `(z,z') ↦ ∫ Q_u(z,w) K_u(w,z') dμ(w)`. -/
noncomputable def rightCompKernel (μ : Measure Phase) (K Q : ℝ → Phase → Phase → ℝ)
    (u : ℝ) (z z' : Phase) : ℝ :=
  ∫ w : Phase, Q u z w * K u w z' ∂μ

lemma adjCompKernel_continuousOn {μ : Measure Phase} [IsProbabilityMeasure μ]
    {S : Set ℝ} {K Q : ℝ → Phase → Phase → ℝ} {CK CQ : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ)
    (hKc : ContinuousOn (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      (S ×ˢ (Set.univ : Set (Phase × Phase))))
    (hQc : ContinuousOn (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2)
      (S ×ˢ (Set.univ : Set (Phase × Phase))))
    (hKb : ∀ u ∈ S, ∀ z z' : Phase, |K u z z'| ≤ CK)
    (hQb : ∀ u ∈ S, ∀ z z' : Phase, |Q u z z'| ≤ CQ) :
    ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      adjCompKernel μ K Q q.1 q.2.1 q.2.2) (S ×ˢ (Set.univ : Set (Phase × Phase))) := by
  refine continuousOn_of_dominated (μ := μ) (bound := fun _ => CK * CQ) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨u, z, z'⟩ := q
    simp only at hq ⊢
    have hKslice : Continuous (fun w : Phase => K u w z) := by
      have hmap : Set.MapsTo (fun w : Phase => ((u, (w, z)) : ℝ × (Phase × Phase)))
          (Set.univ : Set Phase) (S ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun w _ => ⟨hq.1, mem_univ _⟩
      have hmapfn : Continuous (fun w : Phase => ((u, (w, z)) : ℝ × (Phase × Phase))) :=
        (continuous_const (y := u)).prodMk (continuous_id.prodMk continuous_const)
      have hc := hKc.comp hmapfn.continuousOn hmap
      exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
    have hQslice : Continuous (fun w : Phase => Q u w z') := by
      have hmap : Set.MapsTo (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase)))
          (Set.univ : Set Phase) (S ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun w _ => ⟨hq.1, mem_univ _⟩
      have hmapfn : Continuous (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase))) :=
        (continuous_const (y := u)).prodMk (continuous_id.prodMk continuous_const)
      have hc := hQc.comp hmapfn.continuousOn hmap
      exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
    exact (hKslice.aestronglyMeasurable.mul hQslice.aestronglyMeasurable)
  · intro q hq
    obtain ⟨u, z, z'⟩ := q
    simp only at hq ⊢
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hKb u hq.1 w z) (hQb u hq.1 w z') (abs_nonneg _) hCK0
  · exact integrable_const (CK * CQ)
  · filter_upwards with w
    have hKc' : ContinuousOn (fun q : ℝ × (Phase × Phase) => K q.1 w q.2.1)
        (S ×ˢ (Set.univ : Set (Phase × Phase))) := by
      have hmap : Set.MapsTo (fun q : ℝ × (Phase × Phase) => ((q.1, (w, q.2.1)) : ℝ × (Phase × Phase)))
          (S ×ˢ (Set.univ : Set (Phase × Phase))) (S ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun q hq => ⟨hq.1, mem_univ _⟩
      have hmapfn : Continuous (fun q : ℝ × (Phase × Phase) => ((q.1, (w, q.2.1)) : ℝ × (Phase × Phase))) :=
        continuous_fst.prodMk (continuous_const.prodMk (continuous_fst.comp continuous_snd))
      have hc := hKc.comp hmapfn.continuousOn hmap
      simpa [Function.comp_def] using hc
    have hQc' : ContinuousOn (fun q : ℝ × (Phase × Phase) => Q q.1 w q.2.2)
        (S ×ˢ (Set.univ : Set (Phase × Phase))) := by
      have hmap : Set.MapsTo (fun q : ℝ × (Phase × Phase) => ((q.1, (w, q.2.2)) : ℝ × (Phase × Phase)))
          (S ×ˢ (Set.univ : Set (Phase × Phase))) (S ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun q hq => ⟨hq.1, mem_univ _⟩
      have hmapfn : Continuous (fun q : ℝ × (Phase × Phase) => ((q.1, (w, q.2.2)) : ℝ × (Phase × Phase))) :=
        continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd))
      have hc := hQc.comp hmapfn.continuousOn hmap
      simpa [Function.comp_def] using hc
    exact hKc'.mul hQc'

lemma adjCompKernel_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    {S : Set ℝ} {K Q : ℝ → Phase → Phase → ℝ} {CK CQ : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ)
    (hKc : ContinuousOn (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      (S ×ˢ (Set.univ : Set (Phase × Phase))))
    (hQc : ContinuousOn (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2)
      (S ×ˢ (Set.univ : Set (Phase × Phase))))
    (hKb : ∀ u ∈ S, ∀ z z' : Phase, |K u z z'| ≤ CK)
    (hQb : ∀ u ∈ S, ∀ z z' : Phase, |Q u z z'| ≤ CQ)
    {u : ℝ} (hu : u ∈ S) (z z' : Phase) :
    |adjCompKernel μ K Q u z z'| ≤ CK * CQ := by
  have hKslice : Continuous (fun w : Phase => K u w z) := by
    have hmap : Set.MapsTo (fun w : Phase => ((u, (w, z)) : ℝ × (Phase × Phase)))
        (Set.univ : Set Phase) (S ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun w _ => ⟨hu, mem_univ _⟩
    have hmapfn : Continuous (fun w : Phase => ((u, (w, z)) : ℝ × (Phase × Phase))) :=
      (continuous_const (y := u)).prodMk (continuous_id.prodMk continuous_const)
    have hc := hKc.comp hmapfn.continuousOn hmap
    exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
  have hQslice : Continuous (fun w : Phase => Q u w z') := by
    have hmap : Set.MapsTo (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase)))
        (Set.univ : Set Phase) (S ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun w _ => ⟨hu, mem_univ _⟩
    have hmapfn : Continuous (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase))) :=
      (continuous_const (y := u)).prodMk (continuous_id.prodMk continuous_const)
    have hc := hQc.comp hmapfn.continuousOn hmap
    exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
  have hint : Integrable (fun w : Phase => K u w z * Q u w z') μ := by
    refine Integrable.of_bound ((hKslice.mul hQslice).aestronglyMeasurable) (CK * CQ)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hKb u hu w z) (hQb u hu w z') (abs_nonneg _) hCK0
  calc |adjCompKernel μ K Q u z z'|
      = ‖∫ w : Phase, K u w z * Q u w z' ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ w : Phase, ‖K u w z * Q u w z'‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _w : Phase, CK * CQ ∂μ := by
        refine integral_mono_ae hint.norm (integrable_const (CK * CQ))
          (Filter.Eventually.of_forall fun w => ?_)
        simp only []
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hKb u hu w z) (hQb u hu w z') (abs_nonneg _) hCK0
    _ = CK * CQ := by rw [integral_const, probReal_univ, one_smul]

lemma rightCompKernel_continuousOn {μ : Measure Phase} [IsProbabilityMeasure μ]
    {S : Set ℝ} {K Q : ℝ → Phase → Phase → ℝ} {CK CQ : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ)
    (hKc : ContinuousOn (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      (S ×ˢ (Set.univ : Set (Phase × Phase))))
    (hQc : ContinuousOn (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2)
      (S ×ˢ (Set.univ : Set (Phase × Phase))))
    (hKb : ∀ u ∈ S, ∀ z z' : Phase, |K u z z'| ≤ CK)
    (hQb : ∀ u ∈ S, ∀ z z' : Phase, |Q u z z'| ≤ CQ) :
    ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      rightCompKernel μ K Q q.1 q.2.1 q.2.2) (S ×ˢ (Set.univ : Set (Phase × Phase))) := by
  refine continuousOn_of_dominated (μ := μ) (bound := fun _ => CQ * CK) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨u, z, z'⟩ := q
    simp only at hq ⊢
    have hQslice : Continuous (fun w : Phase => Q u z w) := by
      have hmap : Set.MapsTo (fun w : Phase => ((u, (z, w)) : ℝ × (Phase × Phase)))
          (Set.univ : Set Phase) (S ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun w _ => ⟨hq.1, mem_univ _⟩
      have hmapfn : Continuous (fun w : Phase => ((u, (z, w)) : ℝ × (Phase × Phase))) :=
        (continuous_const (y := u)).prodMk (continuous_const.prodMk continuous_id)
      have hc := hQc.comp hmapfn.continuousOn hmap
      exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
    have hKslice : Continuous (fun w : Phase => K u w z') := by
      have hmap : Set.MapsTo (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase)))
          (Set.univ : Set Phase) (S ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun w _ => ⟨hq.1, mem_univ _⟩
      have hmapfn : Continuous (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase))) :=
        (continuous_const (y := u)).prodMk (continuous_id.prodMk continuous_const)
      have hc := hKc.comp hmapfn.continuousOn hmap
      exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
    exact (hQslice.aestronglyMeasurable.mul hKslice.aestronglyMeasurable)
  · intro q hq
    obtain ⟨u, z, z'⟩ := q
    simp only at hq ⊢
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hQb u hq.1 z w) (hKb u hq.1 w z') (abs_nonneg _) hCQ0
  · exact integrable_const (CQ * CK)
  · filter_upwards with w
    have hQc' : ContinuousOn (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 w)
        (S ×ˢ (Set.univ : Set (Phase × Phase))) := by
      have hmap : Set.MapsTo (fun q : ℝ × (Phase × Phase) => ((q.1, (q.2.1, w)) : ℝ × (Phase × Phase)))
          (S ×ˢ (Set.univ : Set (Phase × Phase))) (S ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun q hq => ⟨hq.1, mem_univ _⟩
      have hmapfn : Continuous (fun q : ℝ × (Phase × Phase) => ((q.1, (q.2.1, w)) : ℝ × (Phase × Phase))) :=
        continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk continuous_const)
      have hc := hQc.comp hmapfn.continuousOn hmap
      simpa [Function.comp_def] using hc
    have hKc' : ContinuousOn (fun q : ℝ × (Phase × Phase) => K q.1 w q.2.2)
        (S ×ˢ (Set.univ : Set (Phase × Phase))) := by
      have hmap : Set.MapsTo (fun q : ℝ × (Phase × Phase) => ((q.1, (w, q.2.2)) : ℝ × (Phase × Phase)))
          (S ×ˢ (Set.univ : Set (Phase × Phase))) (S ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun q hq => ⟨hq.1, mem_univ _⟩
      have hmapfn : Continuous (fun q : ℝ × (Phase × Phase) => ((q.1, (w, q.2.2)) : ℝ × (Phase × Phase))) :=
        continuous_fst.prodMk (continuous_const.prodMk (continuous_snd.comp continuous_snd))
      have hc := hKc.comp hmapfn.continuousOn hmap
      simpa [Function.comp_def] using hc
    exact hQc'.mul hKc'

lemma rightCompKernel_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    {S : Set ℝ} {K Q : ℝ → Phase → Phase → ℝ} {CK CQ : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ)
    (hKc : ContinuousOn (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
      (S ×ˢ (Set.univ : Set (Phase × Phase))))
    (hQc : ContinuousOn (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2)
      (S ×ˢ (Set.univ : Set (Phase × Phase))))
    (hKb : ∀ u ∈ S, ∀ z z' : Phase, |K u z z'| ≤ CK)
    (hQb : ∀ u ∈ S, ∀ z z' : Phase, |Q u z z'| ≤ CQ)
    {u : ℝ} (hu : u ∈ S) (z z' : Phase) :
    |rightCompKernel μ K Q u z z'| ≤ CQ * CK := by
  have hQslice : Continuous (fun w : Phase => Q u z w) := by
    have hmap : Set.MapsTo (fun w : Phase => ((u, (z, w)) : ℝ × (Phase × Phase)))
        (Set.univ : Set Phase) (S ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun w _ => ⟨hu, mem_univ _⟩
    have hmapfn : Continuous (fun w : Phase => ((u, (z, w)) : ℝ × (Phase × Phase))) :=
      (continuous_const (y := u)).prodMk (continuous_const.prodMk continuous_id)
    have hc := hQc.comp hmapfn.continuousOn hmap
    exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
  have hKslice : Continuous (fun w : Phase => K u w z') := by
    have hmap : Set.MapsTo (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase)))
        (Set.univ : Set Phase) (S ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun w _ => ⟨hu, mem_univ _⟩
    have hmapfn : Continuous (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase))) :=
      (continuous_const (y := u)).prodMk (continuous_id.prodMk continuous_const)
    have hc := hKc.comp hmapfn.continuousOn hmap
    exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
  have hint : Integrable (fun w : Phase => Q u z w * K u w z') μ := by
    refine Integrable.of_bound ((hQslice.mul hKslice).aestronglyMeasurable) (CQ * CK)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hQb u hu z w) (hKb u hu w z') (abs_nonneg _) hCQ0
  calc |rightCompKernel μ K Q u z z'|
      = ‖∫ w : Phase, Q u z w * K u w z' ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ w : Phase, ‖Q u z w * K u w z'‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _w : Phase, CQ * CK ∂μ := by
        refine integral_mono_ae hint.norm (integrable_const (CQ * CK))
          (Filter.Eventually.of_forall fun w => ?_)
        simp only []
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hQb u hu z w) (hKb u hu w z') (abs_nonneg _) hCQ0
    _ = CQ * CK := by rw [integral_const, probReal_univ, one_smul]

end RieszChaos.ProofsB.SoftGrad
