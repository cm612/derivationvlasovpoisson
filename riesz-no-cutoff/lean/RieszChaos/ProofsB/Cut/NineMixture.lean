module

public import RieszChaos.ProofsB.Cut.NineTotal
public import RieszChaos.ProofsB.Cut.SubMixtureN9Close
public import RieszChaos.ProofsB.Cut.ForestCases

@[expose] public section
namespace RieszChaos.ProofsB

/-- The two physical scale choices use the same score applied to the sampling law. -/
noncomputable def cut_nine_shell (D : CutTrial) (z : ℝ) (N : ℕ) :=
  shellSymmetrisedKernel 2 D.χ ((expScalesCoulomb z).r N) (D.F N)

def cut_nine_mixture : Prop :=
  cut_forest_mixture (fun D => D.α = 2 → D.row = scalesRowCoulomb →
    cut_nine_input D (cut_nine_shell D))

theorem cut_nine_mixture_close (h : cut_nine_mixture) : cut_coul_mixture_midpoint := by
  intro D hα hr hm ha
  obtain ⟨P,hP,hi,hB,hf,he⟩ := cut_nine_total D _ (h D hm ha hα hr)
  exact ⟨P,fun z hz N => (hP z hz N).measurable,fun z hz N => (hP z hz N).transport,
    hi,hB,hf,he⟩

def cut_nine_subcritical : Prop :=
  cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
    D.α ≤ maxSubcriticalAlpha → ∃ P Z W, cut_sub_mix_n9_rows D P Z W)

theorem cut_nine_subcritical_close (h : cut_nine_subcritical) :
    cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_midpoint_shells D) := by
  intro D hm ha hr hα
  obtain ⟨_,_,_,H⟩ := h D hm ha hr hα
  exact cut_sub_mix_n9_close D H

end RieszChaos.ProofsB
