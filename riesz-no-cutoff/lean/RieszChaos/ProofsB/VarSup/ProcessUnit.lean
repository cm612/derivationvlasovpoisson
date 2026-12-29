module

public import RieszChaos.ProofsB.VarSup.ProcessMassLimit
public import RieszChaos.Proofs.HSpath

/-! # Stability of the inverse covariance at a fixed endpoint (TeX 605–660) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory
open scoped Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- Invertibility at the limit follows from the two propagator identities. -/
theorem varSup_process_unit (P : VarSupExperiment hf) (t : processTimeInterval T) :
    IsUnit (1 + A_t P.D.Ufam t) := by
  have ht := mem_profileTimeInterval_of_mem_processTimeInterval t.2
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl,by linarith [hf.hT]⟩
  obtain ⟨h1,h2⟩ := P.D.propagator.inverse h0 ht
  have hU : IsUnit (P.D.Ufam t 0) := ⟨⟨_, P.D.Ufam 0 t, h1, h2⟩,rfl⟩
  have hAA := hU.star.mul hU
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] at hAA
  rwa [A_t, U_t, add_sub_cancel]

/-- The inverse norm stays bounded for all sufficiently fine approximations.
No uniform spectral gap for the approximating sequence is assumed. -/
theorem varSup_inverse_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E}
    {B : ℕ → E →L[ℝ] E} (hu : IsUnit (1 + A))
    (hl : Tendsto B atTop (𝓝 A)) :
    ∃ C : ℝ, ∀ᶠ r in atTop, ‖Ring.inverse (1 + B r)‖ ≤ C := by
  have hc := NormedRing.inverse_continuousAt hu.unit
  rw [IsUnit.unit_spec] at hc
  have hi : Tendsto (fun r => Ring.inverse (1 + B r)) atTop (𝓝 (Ring.inverse (1 + A))) :=
    hc.tendsto.comp (tendsto_const_nhds.add hl)
  exact ⟨_, (hi.norm.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h⟩

end RieszChaos.ProofsB
