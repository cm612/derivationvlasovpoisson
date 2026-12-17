module

public import CoulombCutoff.Infra.VP.LocalExistence
public import CoulombCutoff.Infra.VP.AprioriBound
public import CoulombCutoff.Infra.VP.Continuation

/-!
# Global existence forward in time

Realises global existence "with bounded spatial density" (rev4 L277--279, Grass, Thm 4.2.1;
infrastructure I5; node A.I5.3, E1) by continuation from local existence (A.I5.2) using the a priori
bound (A.I5.1). Lean form: a solution on `(-δ, ∞)` for some `δ > 0` with `f 0 = f_in`.
Proof (harness/notes/A.I5.md): local solution on `(-δ₀, δ₀)` (`vp_local_existence_uniform`),
continuation steps of length depending only on the time bound (`vp_extend_forward`: restart with
the local theorem, a priori bound for the restart datum, gluing at the restart time only),
exhaustion (`exists_limit_of_extend`, `IsClassicalVPSolutionOn.of_iUnion`). No uniqueness is used.
-/

@[expose] public section

namespace CoulombCutoff

/-- Forward global existence (A.I5.3): for a short datum there are `δ > 0` and a classical
solution on `(-δ, ∞)` with `f 0 = f_in`. -/
theorem vp_global_existence_forward {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {c M B : ℝ}
    {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ f : ℝ → Phase → ℝ,
      IsClassicalVPSolutionOn ω (Set.Ioi (-δ)) f ∧ f 0 = fin := by
  obtain ⟨A, hA⟩ := IsShortDatum.isLocalDatum c M B
  obtain ⟨δ₀, hδ₀, hloc⟩ := vp_local_existence_uniform hω A c
  obtain ⟨f₀, hf₀, hf₀0, hf₀reg⟩ := hloc fin (hA fin hfin)
  have h₀ : IsGoodForward ω δ₀ fin δ₀ f₀ :=
    ⟨hf₀, hf₀0, fun t ht => hf₀reg t ⟨by linarith [ht.1], ht.2⟩⟩
  obtain ⟨S, F, f, hSm, hS, hP, hfF⟩ := exists_limit_of_extend (IsGoodForward ω δ₀ fin) hδ₀ h₀
    (fun T => by
      obtain ⟨h, hh, hext⟩ := vp_extend_forward hω c M B δ₀ hδ₀ T
      exact ⟨h, hh, fun S f hS hST hPf => hext fin S f hfin hS hST hPf⟩)
  have hJ : Monotone (fun n => Set.Ioo (-δ₀) (S n - 1)) := fun n m hnm =>
    Set.Ioo_subset_Ioo_right (by linarith [hSm hnm])
  have hsol := IsClassicalVPSolutionOn.of_iUnion hJ (F := F)
    (fun n => (hP n).2.1.mono isOpen_Ioo Set.ordConnected_Ioo
      (Set.Ioo_subset_Ioo_right (by linarith)))
    (fun n t ht => hfF n t ht.2.le)
  have hU : (⋃ n, Set.Ioo (-δ₀) (S n - 1)) = Set.Ioi (-δ₀) := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨n, h, -⟩; exact h
    · intro h
      obtain ⟨n, hn⟩ := (hS.eventually_gt_atTop (t + 1)).exists
      exact ⟨n, h, by linarith⟩
  rw [hU] at hsol
  refine ⟨δ₀, hδ₀, f, hsol, ?_⟩
  obtain ⟨n, hn⟩ := (hS.eventually_gt_atTop 1).exists
  rw [hfF n 0 (by linarith), (hP n).2.2.1]

end CoulombCutoff
