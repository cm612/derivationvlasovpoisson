module

public import RieszChaos.Loss.GaussianPathLossInputs
public import RieszChaos.Loss.PathLossBackwardDefs
public import RieszChaos.ProofsB.AdjointRep

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma m3_memLp_of_bound {μ : Measure Phase} [IsFiniteMeasure μ]
    {g : Phase → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    MemLp g 2 μ := by
  refine MemLp.of_bound hg.aestronglyMeasurable (max C 0) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs]
  exact (hC z).trans (le_max_left _ _)

lemma m3_isCbOneBound_abs_le {g : Phase → ℝ} {A : ℝ}
    (hg : IsCbOneBound g A) (z : Phase) : |g z| ≤ A := by
  have h := hg.2.2 z
  have hn : 0 ≤ ‖fderiv ℝ g z‖ := norm_nonneg _
  linarith

lemma m3_isCbOneBound_contDiff {g : Phase → ℝ} {A : ℝ}
    (hg : IsCbOneBound g A) : ContDiff ℝ 1 g := hg.2.1

noncomputable def m3_backwardLp {μ : Measure Phase} [IsFiniteMeasure μ]
    {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) A) (t : ℝ) :
    Lp ℝ 2 μ := by
  classical
  exact if ht : t ∈ profileTimeInterval T then
    (m3_memLp_of_bound ((hA t ht).2.1.continuous)
      (fun z => m3_isCbOneBound_abs_le (hA t ht) z)).toLp (a t)
  else 0

lemma m3_backwardLp_coeFn {μ : Measure Phase} [IsFiniteMeasure μ]
    {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) A)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ((m3_backwardLp (μ := μ) hA t : Lp ℝ 2 μ) : Phase → ℝ) =ᵐ[μ] a t := by
  classical
  simp only [m3_backwardLp, dite_eq_left ht]
  exact MemLp.coeFn_toLp _

lemma m3_backwardLp_memLp {μ : Measure Phase} [IsFiniteMeasure μ]
    {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) A)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    MemLp (a t) 2 μ :=
  m3_memLp_of_bound ((hA t ht).2.1.continuous)
    (fun z => m3_isCbOneBound_abs_le (hA t ht) z)

lemma m3_backwardLp_eq_toLp {μ : Measure Phase} [IsFiniteMeasure μ]
    {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) A)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    m3_backwardLp (μ := μ) hA t = (m3_backwardLp_memLp (μ := μ) hA ht).toLp (a t) := by
  classical
  simp only [m3_backwardLp, dite_eq_left ht]

lemma m3_backwardLp_continuousOn {μ : Measure Phase} [IsFiniteMeasure μ]
    {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : ∀ t ∈ profileTimeInterval T, IsCbOneBound (a t) A)
    (hcont : ContinuousOn (fun p : ℝ × Phase => a p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase))) :
    ContinuousOn (fun t : ℝ => m3_backwardLp (μ := μ) hA t)
      (profileTimeInterval T) := by
  have h := continuousOn_toLp_of_joint_continuous (μ := μ) (T := T + 1)
    (g := a) (C := A)
    (by simpa [profileTimeInterval] using hcont)
    (by simpa [profileTimeInterval] using fun r hr z => m3_isCbOneBound_abs_le (hA r hr) z)
    (by
      intro r hr
      exact m3_memLp_of_bound ((hA r (by simpa [profileTimeInterval] using hr)).2.1.continuous)
        (fun z => m3_isCbOneBound_abs_le (hA r (by simpa [profileTimeInterval] using hr)) z))
  refine h.congr ?_
  intro t ht
  have ht' : t ∈ profileTimeInterval T := ht
  have hIcc : t ∈ Set.Icc (0 : ℝ) (T + 1) := by simpa [profileTimeInterval] using ht'
  classical
  simp [m3_backwardLp, ht', hIcc]

end RieszChaos.ProofsB
