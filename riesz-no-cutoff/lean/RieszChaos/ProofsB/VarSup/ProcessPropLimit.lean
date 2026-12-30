module

public import RieszChaos.ProofsB.VarSup.ProcessGramLimit
public import RieszChaos.ProofsB.VarSup.ProcessDefectLimit

/-! # Hilbert–Schmidt approximation of the propagator (TeX 605–647) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory
open scoped Topology InnerProduct

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
  {χ : ℝ → ℝ} {R : ℕ → ℝ}

/-- Convergence of the differences does not require the propagators themselves
to be Hilbert–Schmidt. -/
def VarSupPropagatorLimit (P : VarSupExperiment hf)
    (D : ∀ r : ℕ, RegularisedBackwardData α T f χ (R r)) : Prop :=
  ∀ t : processTimeInterval T,
    ∃ h : ∀ r, IsHilbertSchmidt ((D r).UR t 0 - P.D.Ufam t 0),
      Tendsto (fun r => hsNorm _ (h r)) atTop (𝓝 0)

theorem varSup_propagator_limit (P : VarSupExperiment hf)
    (D : ∀ r : ℕ, RegularisedBackwardData α T f χ (R r)) (h : VarSupPropagatorLimit P D) :
    VarSupDefectLimit P D := by
  intro t
  let U := P.D.Ufam t 0
  let V (r : ℕ) := (D r).UR t 0
  obtain ⟨hd,hl⟩ := h t
  have ho : Tendsto V atTop (𝓝 U) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ => norm_nonneg _) (fun r => varSup_hs_op_bound _ (hd r)) hl
  have heq (r : ℕ) : A_t_R (D r).UR t - A_t P.D.Ufam t = (V r)† ∘L V r - U† ∘L U := by
    dsimp only [A_t_R,P_R,A_t,U_t,U,V]
    abel
  simp_rw [heq]
  exact varSup_gram_limit U V hd hl ho

end RieszChaos.ProofsB
