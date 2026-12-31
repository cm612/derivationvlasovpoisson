module

public import RieszChaos.ProofsB.ZeroSub.ZsbRegClamp

/-! # Removing the force cutoff from the limiting propagator -/
@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter RieszChaos.Proofs RieszChaos.FlatM4
open scoped Topology

variable {α β T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

theorem zsb_primitive_diff (hα : IsRieszExponent α) (hab : α < β) (hb : β < 2)
    (hf : FlatProfile α T f) (D : LinearisedData α T f) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ Q : ZsbBackwardData D f χ R,
      ContinuousOn Q.TR (profileTimeInterval T) → ∀ s ∈ profileTimeInterval T,
        ∃ h : IsHilbertSchmidt (∫ r in (0:ℝ)..s, D.Tfam r - Q.TR r),
          hsNorm _ h ≤ C * (2*R)^(β-α) := by
  have hβ : IsRieszExponent β := ⟨hα.one_lt.trans hab,by linarith⟩
  have hv : ZsbVisits β T f D.Φ := zst_loss_shells hα hf D.frame ⟨hβ.one_lt,hb⟩
  obtain ⟨C,hC,hc⟩ := zsb_primitive_bound hf hv
  obtain ⟨B,hB,hb'⟩ := zst_flat_diff hα hf D hβ hab hχ
  refine ⟨C * B * Real.sqrt (T+1), by positivity, fun R hR Q hQ s hs => ?_⟩
  let K := fun r x y => pulledBackKernel α f D.Φ (kpProj 0 (T+1) r) x y -
    regularisedPulledBackKernel α χ R f D.Φ (kpProj 0 (T+1) r) x y
  have hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2) :=
    (zsb_clamp_measurable hα hf D).sub (zsb_reg_clamp hα hf D hχ hR)
  have hr : ∀ t ∈ profileTimeInterval T,
      RepresentsIntegralOperator (K t) (D.Tfam t - Q.TR t) := by
    intro t ht
    unfold K
    rw [kpProj_of_mem ht]
    exact zsb_difference_rep hα (hab.trans hb) hf D hχ hR Q ht
  have h := hc (fun r => D.Tfam r - Q.TR r) K (D.T_continuous.sub hQ)
    hm hr (B * (2*R)^(β-α)) (by positivity) (by
      intro t ht
      unfold K
      rw [kpProj_of_mem ht]
      exact hb' R hR t ht) 0 (pr_zero_mem_interval hf) s hs hs.1
  obtain ⟨hh,hbound⟩ := h
  refine ⟨hh,hbound.trans ?_⟩
  rw [sub_zero, mul_right_comm (C * B), mul_assoc C B]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) (by positivity)

theorem zsb_evolution (hα : IsRieszExponent α) (hab : α < β) (hb : β < 2)
    (hf : FlatProfile α T f) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ Q : ZsbBackwardData D f χ R,
      ContinuousOn Q.TR (profileTimeInterval T) →
      (∀ t ∈ profileTimeInterval T, ‖Q.TR t‖ ≤ M) → ∀ t ∈ profileTimeInterval T,
      ∃ h : IsHilbertSchmidt (Q.UR t 0 - D.Ufam t 0), hsNorm _ h ≤ C * (2*R)^(β-α) := by
  obtain ⟨N,hN⟩ := isCompact_Icc.exists_bound_of_continuousOn D.T_continuous
  obtain ⟨B,hB,hb'⟩ := zsb_primitive_diff hα hab hb hf D hχ
  obtain ⟨C,hC,hc⟩ := varSup_prop_hs (μ := vlasovMeasure f 0)
    (b := T+1) (by linarith [hf.hT]) (le_max_of_le_right hM : 0 ≤ max N M)
  refine ⟨C * B, by positivity, fun R hR Q hQ hm t ht => ?_⟩
  rw [mul_assoc C]
  exact hc D.propagator Q.prop D.T_continuous hQ
    (fun r hr => ⟨le_max_of_le_left (hN r hr),le_max_of_le_right (hm r hr)⟩)
    t ht _ (by positivity) (fun s hs => hb' R hR Q hQ s ⟨hs.1,hs.2.trans ht.2⟩)

#print axioms zsb_primitive_diff
#print axioms zsb_evolution

end RieszChaos.ProofsB
