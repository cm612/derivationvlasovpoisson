module

public import ChaosF.Setting.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory

/-- A straight segment may pass through the soft-core singularity once.
Continuity and integrability let the two one-sided fundamental theorems
be joined there without assuming differentiability at zero. -/
theorem signed_incr_segment (D : Pos → Pos) (hD : Continuous D)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ D x) (Y Q : Pos)
    (hi : IntervalIntegrable (fun t : ℝ => fderiv ℝ D (Y+t • Q) Q) volume 0 1) :
    D (Y+Q)-D Y = ∫ t in (0:ℝ)..1, fderiv ℝ D (Y+t • Q) Q := by
  by_cases hQ : Q=0
  · subst Q
    simp
  let p := fun t : ℝ => Y+t • Q
  let f := D ∘ p
  let f' := fun t : ℝ => fderiv ℝ D (p t) Q
  have hpc : Continuous p := by unfold p; fun_prop
  have hfc : Continuous f := hD.comp hpc
  have hp : Function.Injective p := by
    intro t u hu
    exact smul_left_injective ℝ hQ (add_left_cancel hu)
  have hf (t : ℝ) (h : p t ≠ 0) : HasDerivAt f (f' t) t := by
    have hh : HasDerivAt p Q t := by
      simpa only [p,id_eq,one_smul] using ((hasDerivAt_id t).smul_const Q).const_add Y
    exact (hd (p t) h).hasFDerivAt.comp_hasDerivAt t hh
  have hf0 : f 0 = D Y := by simp [f,p]
  have hf1 : f 1 = D (Y+Q) := by simp [f,p]
  change D (Y+Q)-D Y = ∫ t in (0:ℝ)..1, f' t
  rw [←hf0,←hf1]
  by_cases hz : ∃ t ∈ Ioo (0:ℝ) 1, p t=0
  · obtain ⟨c,hc,hpc₀⟩ := hz
    have hleft : IntervalIntegrable f' volume 0 c := hi.mono_set (by
      rw [uIcc_of_le hc.1.le,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hc.2.le)
    have hright : IntervalIntegrable f' volume c 1 := hi.mono_set (by
      rw [uIcc_of_le hc.2.le,uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hc.1.le le_rfl)
    have hl : (∫ t in (0:ℝ)..c,f' t) = f c-f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.1.le hfc.continuousOn
        (fun t ht => hf t (fun hpt => (ne_of_lt ht.2) (hp (hpt.trans hpc₀.symm)))) hleft
    have hr : (∫ t in c..(1:ℝ),f' t) = f 1-f c :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.2.le hfc.continuousOn
        (fun t ht => hf t (fun hpt => (ne_of_gt ht.1) (hp (hpt.trans hpc₀.symm)))) hright
    rw [←intervalIntegral.integral_add_adjacent_intervals hleft hright,hl,hr]
    abel
  · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hfc.continuousOn
      (fun t ht => hf t (fun h => hz ⟨t,ht,h⟩)) hi).symm

end ChaosF.S7
