module

public import RieszChaos.ProofsB.VarSup.ProcessDifference
public import RieszChaos.ProofsB.VarSup.ProcessPrimitiveHS
public import RieszChaos.ProofsB.VarSup.ProcessPropHS
public import RieszChaos.ProofsB.VarSup.ProcessPropLimit

/-! # Removing the cutoff in the subcritical evolution (TeX 580–648) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal Topology

variable {α β T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {hf : BaseProfile α T f}

theorem varSup_evolution_bound (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (hab : α < β) (hb : β < 2) (hχ : SmoothCutoff χ)
    (D : LinearisedPropagatorData α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ A : RegularisedBackwardData α T f χ R, A.base = D →
      ∀ t ∈ processTimeInterval T, ∃ h : IsHilbertSchmidt (A.UR t 0 - D.Ufam t 0),
        hsNorm _ h ≤ C * (2*R)^(β-α) := by
  have hβ : IsRieszExponent β := ⟨hα.1.trans hab,by linarith⟩
  have hT : (0:ℝ) ≤ T+1 := by linarith [hf.hT]
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn D.T_continuous
  obtain ⟨N,hN,hn⟩ := varSup_reg_schur hf hα hχ D.frame
  obtain ⟨C,hC,hc⟩ := varSup_prop_hs (μ := vlasovMeasure f 0) hT
    (le_max_of_le_right hN : 0 ≤ max M N)
  obtain ⟨B,hB,hk⟩ := varSup_generator_difference hf hα hβ hab hχ D
  obtain ⟨J,hJ,hj⟩ := varSup_primitive_hs hf D.frame ⟨hβ.1,hb⟩
  refine ⟨C * (J * B),by positivity,?_⟩
  intro R hR A he t ht
  obtain ⟨K,L,hm,hu,hr,hb'⟩ := hk R hR A he
  have hpc := A.regularisedPropagator
  rw [he] at hpc
  have hct := rb_regTR_continuousOn hα hf hχ hR D.frame hpc.represents
  have hp := hj (fun r => D.Tfam r - A.TR r) K (D.T_continuous.sub hct) hm L hu hr
    (B * (2*R)^(β-α)) (by positivity) hb'
  have hbound (r : ℝ) (hr : r ∈ profileTimeInterval T) :
      ‖D.Tfam r‖ ≤ max M N ∧ ‖A.TR r‖ ≤ max M N :=
    ⟨le_max_of_le_left (hM r hr),
      le_max_of_le_right ((hn R hR r hr).2 _ (hpc.represents r hr))⟩
  rw [mul_assoc C, mul_assoc J]
  exact hc D.propagator hpc D.T_continuous hct hbound t
    (mem_profileTimeInterval_of_mem_processTimeInterval ht) _
    (by positivity) fun s hs => hp s ⟨hs.1,hs.2.trans ht.2⟩

theorem varSup_evolution_limit (P : VarSupExperiment hf) (hα : IsRieszExponent α)
    (h2 : α < 2) (hχ : SmoothCutoff χ) {R : ℕ → ℝ}
    (hR : ∀ r, 0 < R r) (hr : Tendsto R atTop (𝓝 0))
    (D : ∀ r, RegularisedBackwardData α T f χ (R r))
    (hd : ∀ r, (D r).base = varSupPropagatorBase hα hf P.D) :
    VarSupPropagatorLimit P D := by
  obtain ⟨β,hab,hb⟩ := exists_between h2
  obtain ⟨C,hC,h⟩ := varSup_evolution_bound hf hα hab hb hχ
    (varSupPropagatorBase hα hf P.D)
  have hp := sub_pos.mpr hab
  have ht : Tendsto (fun n => C * (2 * R n) ^ (β-α)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      ((hr.const_mul 2).rpow_const (p := β-α) (Or.inr hp.le)).const_mul C
  intro t
  choose hw hw' using fun r => h (R r) (hR r) (D r) (hd r) t t.2
  exact ⟨hw,squeeze_zero (fun _ => hsNorm_nonneg _ _) hw' ht⟩

end RieszChaos.ProofsB
