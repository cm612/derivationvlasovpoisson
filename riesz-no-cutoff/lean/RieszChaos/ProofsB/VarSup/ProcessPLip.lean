module

public import RieszChaos.ProofsB.VarSup.ProcessGramBound
public import RieszChaos.ProofsB.VarSup.ProcessTRHS
public import RieszChaos.ProofsB.VarSup.ProcessULip
public import RieszChaos.Proofs.RegBackward1

/-! # Terminal time dependence of the regularized Gram operator (TeX 580–626) -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set RieszChaos.Proofs

theorem varSup_process_p_lip {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (h2 : α < 2)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ D : RegularisedBackwardData α T f χ R, D.base.Φ = Φ →
      ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      ∃ h : IsHilbertSchmidt (P_R D.UR s t - P_R D.UR s u),
        hsNorm _ h ≤ C / R * dist t u := by
  obtain ⟨C,hC,hc⟩ := varSup_process_tr_hs hf hα h2 hχ hΦ
  obtain ⟨B,hB,hb⟩ := varSup_reg_schur hf hα hχ hΦ
  have hT : (0:ℝ) ≤ T+1 := by linarith [hf.hT]
  let M : ℝ := ∑' n : ℕ, (B * (T+1)) ^ n / n.factorial
  have hM : 0 ≤ M := tsum_nonneg fun n => by positivity
  refine ⟨2*M*C*M, by positivity,?_⟩
  intro R hR hR' D hd s hs t ht u hu
  have hp := D.regularisedPropagator
  rw [hd] at hp
  have hct := rb_regTR_continuousOn hα hf hχ hR hΦ hp.represents
  have htr (r : ℝ) (hr : r ∈ profileTimeInterval T) : ‖D.TR r‖ ≤ B :=
    (hb R hR r hr).2 _ (hp.represents r hr)
  have hm (v : ℝ) (hv : v ∈ profileTimeInterval T) (w : ℝ) (hw : w ∈ profileTimeInterval T) :
      ‖D.UR v w‖ ≤ M := varSup_prop_bound hT hp hct B hB htr hv hw
  have h := varSup_process_u_lip hT hp hct (div_nonneg hC hR.le) hM
    (hc R hR hR' D hd) hm hs hu ht
  obtain ⟨ha,he⟩ := varSup_gram_bound hM (hm t ht s hs) (hm u hu s hs) h
  exact ⟨ha,he.trans_eq (by rw [dist_comm u t]; ring)⟩

end RieszChaos.ProofsB
