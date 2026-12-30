module

public import RieszChaos.ProofsB.VarSup.ProcessOpLimit
public import RieszChaos.ProofsB.VarSup.ProcessKlein
public import RieszChaos.ProofsB.VarSup.ProcessUnit
public import RieszChaos.ProofsB.VarSup.ProcessHSLimit

/-! # From convergence of covariance defects to the quadratic limit (TeX 605–647) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory
open scoped Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
  {χ : ℝ → ℝ} {R : ℕ → ℝ}

/-- One Hilbert–Schmidt limit at each time suffices for the whole spectral step. -/
def VarSupDefectLimit (P : VarSupExperiment hf)
    (D : ∀ r : ℕ, RegularisedBackwardData α T f χ (R r)) : Prop :=
  ∀ t : processTimeInterval T,
    ∃ h : ∀ r, IsHilbertSchmidt (A_t_R (D r).UR t - A_t P.D.Ufam t),
      Tendsto (fun r => hsNorm _ (h r)) atTop (𝓝 0)

theorem varSup_defect_limit (P : VarSupExperiment hf) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hR : ∀ r, 0 < R r)
    (D : ∀ r : ℕ, RegularisedBackwardData α T f χ (R r)) (h : VarSupDefectLimit P D) :
    VarSupOperatorLimit P D := by
  intro t
  let A := A_t P.D.Ufam t
  let B (r : ℕ) := A_t_R (D r).UR t
  have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl,by linarith [hf.hT]⟩
  have hu : IsUnit (1 + A) := varSup_process_unit P t
  have hv (r : ℕ) : IsUnit (1 + B r) :=
    by simpa only [B,A_t_R,sub_eq_add_neg] using Proofs.hp_isUnit_one_sub (D r) h0 ht
  have hA : IsHilbertSchmidt A := varSup_process_mass_hs P t
  have hB (r : ℕ) : IsHilbertSchmidt (B r) :=
    (varSup_reg_norm hα hf hχ (hR r) (D r) t).2.choose
  have hb (r : ℕ) : Nonempty (HasSpectralResolution (B r)) :=
    Proofs.bt_spectral (D r).regularisedPropagator h0 ht (hB r)
  obtain ⟨hd,hl⟩ := h t
  obtain ⟨ho,hn⟩ := varSup_hs_limit A B hA hB hd hl
  exact ⟨ho, ⟨hB,hn⟩, varSup_klein_limit A B (varSupProcessRes P t)
    (fun r => (hb r).some) (Ring.inverse (1 + A)) (fun r => Ring.inverse (1 + B r))
    (Ring.inverse_mul_cancel _ hu) (fun r => Ring.inverse_mul_cancel _ (hv r))
    (varSup_inverse_bound hu ho) hA hB hd hl hn⟩

end RieszChaos.ProofsB
