module

public import RieszChaos.ProofsB.ZeroSub.ZsbEvolution
public import RieszChaos.ProofsB.ZeroSub.ZskGramGap
public import RieszChaos.ProofsB.ZeroSub.ZscTraceFixedR

/-! # Uniform bounds for the regularised covariance defect -/
@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter RieszChaos.Proofs RieszChaos.I1
open scoped Topology InnerProductSpace InnerProduct

variable {α T : ℝ} {f g : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

theorem zsb_ur_bound (hT : 0 < T) {M : ℝ} (hM : 0 ≤ M) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ {α : ℝ} {f g : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}
      {D : LinearisedData α T f} (Q : ZsbBackwardData D g χ R),
      ContinuousOn Q.TR (profileTimeInterval T) →
      (∀ t ∈ profileTimeInterval T, ‖Q.TR t‖ ≤ M) →
      ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T, ‖Q.UR t s‖ ≤ N := by
  refine ⟨∑' n : ℕ, (M * (T+1)) ^ n / n.factorial, tsum_nonneg (fun n => by positivity), ?_⟩
  intro α f g χ R D Q hc hm t ht s hs
  exact varSup_prop_bound (b := T+1) (by linarith) Q.prop hc M hM hm ht hs

theorem zsb_cutoff_hs (hα : IsRieszExponent α) {β : ℝ} (hab : α < β) (hb : β < 2)
    (hf : FlatProfile α T f) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ Q : ZsbBackwardData D f χ R,
      ContinuousOn Q.TR (profileTimeInterval T) →
      (∀ t ∈ profileTimeInterval T, ‖Q.TR t‖ ≤ M) → ∀ t ∈ profileTimeInterval T,
      ∃ h : IsHilbertSchmidt (A_t_R Q.UR t - A_t D.Ufam t),
        hsNorm _ h ≤ C * (2*R)^(β-α) := by
  obtain ⟨B,hB,hb'⟩ := zsb_evolution hα hab hb hf D hχ hM
  obtain ⟨N,hN,hn⟩ := zsb_ur_bound hf.hT hM
  obtain ⟨L,hL,hl⟩ := zsb_U_forward_norm_bound hf.hT D
  refine ⟨(L+N)*B, by positivity, fun R hR Q hc hm t ht => ?_⟩
  obtain ⟨hd,hd'⟩ := hb' R hR Q hc hm t ht
  obtain ⟨hh,hh'⟩ := zsk_gram_gap_hs hd
  have he : (1 - (D.Ufam t 0)† ∘L D.Ufam t 0) - (1 - (Q.UR t 0)† ∘L Q.UR t 0) =
      A_t_R Q.UR t - A_t D.Ufam t := by
    unfold A_t_R P_R A_t U_t
    abel
  rw [← he, mul_assoc]
  exact ⟨hh,hh'.trans (mul_le_mul
    (add_le_add (hl t ht) (hn Q hc hm t ht 0 (FlatM4.pr_zero_mem_interval hf)))
    hd' (hsNorm_nonneg _ _) (by positivity))⟩

#print axioms zsb_ur_bound
#print axioms zsb_cutoff_hs

end RieszChaos.ProofsB

