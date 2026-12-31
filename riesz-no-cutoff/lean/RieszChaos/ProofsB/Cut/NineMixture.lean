module

public import RieszChaos.ProofsB.Cut.NineTotal
public import RieszChaos.ProofsB.Cut.SubMixtureN9Close
public import RieszChaos.ProofsB.Cut.ForestCases
public import RieszChaos.ProofsB.Cut.MixScoreTrial

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

/-- The shell kernel of the symbol of the trial, separately centred under the sampling law. -/
noncomputable def cut_nine_shell (D : CutTrial) (z : ℝ) (N : ℕ) :=
  cut_mix_q D ((expScalesCoulomb z).r N) N

def cut_nine_mixture : Prop :=
  cut_forest_mixture (fun D => D.α = 2 → D.row = scalesRowCoulomb →
    cut_nine_input D (cut_nine_shell D))

theorem cut_nine_mixture_close (h : cut_nine_mixture) : cut_coul_mixture_midpoint := by
  intro D hα hr hm ha
  obtain ⟨P,hP,hi,hB,hf,he⟩ := cut_nine_total D _ (h D hm ha hα hr)
  exact ⟨P,fun z hz N => (hP z hz N).measurable,fun z hz N => (hP z hz N).transport,
    hi,hB,hf,he⟩

/-- Below the Coulomb exponent the shell kernel of the symbol is that of the score. -/
theorem cut_sub_midpoint_shells_of_mix (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha : ∀ N, D.a N = velocityScore (D.F N))
    (h : cut_sub_mix_midpoint_shells D) : cut_sub_midpoint_shells D := by
  obtain ⟨P,C,hC,δ,hδ,H⟩ := h
  refine ⟨P,C,hC,δ,hδ,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N H hN z hz
  refine ⟨(H z hz).1,fun s hs => ?_⟩
  have hNp : 0 < (N:ℝ) := by exact_mod_cast hN
  have hr : 0 < (expScalesSubcritical z).r N := by
    simp only [expScalesSubcritical,expScales,lengthScale]
    positivity
  have he : cut_sub_mix_midpoint_kernel D z N s = cut_sub_midpoint_kernel D z N s :=
    cut_mix_q_score D hm ha hN hs hr
  have h := (H z hz).2 s hs
  unfold MicroIntegrable cut_sub_stage_error at h ⊢
  rwa [he] at h

def cut_nine_subcritical : Prop :=
  cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
    D.α ≤ maxSubcriticalAlpha → ∃ P Z W, cut_sub_mix_n9_rows D P Z W)

theorem cut_nine_subcritical_close (h : cut_nine_subcritical) :
    cut_forest_mixture (fun D => D.row = scalesRowSubcritical →
      D.α ≤ maxSubcriticalAlpha → cut_sub_midpoint_shells D) := by
  intro D hm ha hr hα
  obtain ⟨_,_,_,H⟩ := h D hm ha hr hα
  exact cut_sub_midpoint_shells_of_mix D hm
    (cut_mix_symbol_score ha (hα.trans_lt (by norm_num [maxSubcriticalAlpha])))
    (cut_sub_mix_n9_close D H)

end RieszChaos.ProofsB
