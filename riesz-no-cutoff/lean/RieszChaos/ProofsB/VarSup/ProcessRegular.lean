module

public import RieszChaos.ProofsB.VarSup.ProcessRegTime
public import RieszChaos.ProofsB.VarSup.ProcessRegTrace
public import RieszChaos.ProofsB.VarSup.ProcessQuadratic

/-! # The regularized backward solution as a quadratic approximant (TeX 505–639) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

variable {χ : ℝ → ℝ} {R : ℝ}

theorem varSup_reg_moment (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : processTimeInterval T,
      |RieszChaos.m (A_t_R D.UR t) - RieszChaos.m (A_t_R D.UR s)| ≤ L * dist s t ∧
      (∫ p, (-D.Pkernel 0 t p.1 p.2 - -D.Pkernel 0 s p.1 p.2)^2
        ∂(vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤ L * dist s t ^ 2 := by
  let _ := isProbabilityMeasure_vlasovMeasure_zero hbase
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl,by linarith [hbase.hT]⟩
  obtain ⟨B,hB,ht⟩ := varSup_reg_time hα hbase hχ hR D
  obtain ⟨A,hA,ha⟩ := varSup_reg_trace hα hbase hχ hR D ⟨B,hB,ht⟩
  refine ⟨max A (B^2),le_max_of_le_left hA,?_⟩
  intro s t
  refine ⟨(ha s t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg),?_⟩
  have hs := mem_profileTimeInterval_of_mem_processTimeInterval s.2
  have hu := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rw [← mul_pow]
  have hi := fun u (h : u ∈ profileTimeInterval T) =>
    (D.phase_contDiff 0 h0 u h).continuous
  have hmeas : Continuous (fun p : Phase × Phase =>
      (-D.Pkernel 0 t p.1 p.2 - -D.Pkernel 0 s p.1 p.2)^2) :=
    ((hi t hu).neg.sub (hi s hs).neg).pow 2
  have hle (p : Phase × Phase) :
      (-D.Pkernel 0 t p.1 p.2 - -D.Pkernel 0 s p.1 p.2)^2 ≤ (B * dist s t)^2 := by
    rw [neg_sub_neg,Subtype.dist_eq,Real.dist_eq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ht 0 h0 s hs t hu p.1 p.2) _
  let ν := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  have hc := integrable_const (μ := ν) ((B * dist s t)^2)
  have he := hc.mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun p => by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hle p)
  simpa using integral_mono he hc hle

/-- The sign of the initial kernel is fixed by A = -P. -/
noncomputable def varSupRegQuadratic (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) :
    VarSupQuadratic (vlasovMeasure f 0) T := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl,by linarith [hbase.hT]⟩
  have ht (t : processTimeInterval T) := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  refine {
    K := fun t x y => -D.Pkernel 0 t x y
    c := fun t => RieszChaos.m (A_t_R D.UR t)
    meas := fun t => (D.phase_contDiff 0 h0 t (ht t)).continuous.neg.measurable
    bounded := ?_
    centre := ?_
    cont := ?_
    time := varSup_reg_moment hα hbase hχ hR D }
  · obtain ⟨B,hB,hb⟩ := D.bounded
    exact fun t => ⟨B,hB,fun x y => by simpa only [abs_neg] using hb 0 h0 t (ht t) x y⟩
  · intro t
    obtain ⟨hr,hc⟩ := D.centred 0 h0 t (ht t)
    constructor
    · intro x
      rw [integral_neg,hr,neg_zero]
    · intro y
      rw [integral_neg,hc,neg_zero]
  · intro x y
    exact (D.joint_continuous.comp_continuous
      ((continuous_const.prodMk continuous_subtypeVal).prodMk continuous_const)
      (fun t => ⟨⟨h0,ht t⟩,mem_univ (x,y)⟩)).neg

end RieszChaos.ProofsB
