module
public import RieszChaos.ProofsB.SignCore.SgePathOuterRegular
public import RieszChaos.ProofsB.SignCore.SgePathUpdateReg

@[expose] public section
open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- A force summand has bounded crude jets on every time prefix of the full update. -/
theorem sge_path_force_jets {N J : ℕ} {h : ℝ}
    (P Q : Config N → ℝ → Phase)
    (G : Phase × Phase → Pos) {A : ℝ} (hA : 0 ≤ A) (hG : ContDiff ℝ (J : ℕ∞) G)
    (hGb : ∀ j ≤ J, ∀ z, ‖iteratedFDeriv ℝ j G z‖ ≤ A)
    (hP : ∃ R, 1 ≤ R ∧ SgePathTimeReg P J h R)
    (hQ : ∃ R, 1 ≤ R ∧ SgePathTimeReg Q J h R) :
    ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧ ∀ u ∈ Icc 0 h,
      SgePathTimeJets (fun x t => G (P x t, Q x t)) J u B := by
  obtain ⟨R, hR, hP⟩ := hP
  obtain ⟨R', hR', hQ⟩ := hQ
  let D := max R R'
  have hD : 0 ≤ D := (zero_le_one.trans hR).trans (le_max_left _ _)
  let B (j : ℕ) := (j.factorial : ℝ) * A * D^j
  have hReg := (hP.increase (zero_le_one.trans hR) (le_max_left _ R')).prod
    (hQ.increase (zero_le_one.trans hR') (le_max_right R _))
  have hJets := sge_path_time_comp hReg hG hGb
  refine ⟨B, fun j => by dsimp [B]; positivity, fun u hu => ?_⟩
  have hsub : Icc (0 : ℝ) u ⊆ Icc 0 h := Icc_subset_Icc_right hu.2
  exact ⟨fun t ht => hJets.smooth t (hsub ht), fun j hj x => (hJets.time j hj x).mono hsub,
    fun j hj t ht x => hJets.bound j hj t (hsub ht) x⟩

#print axioms sge_path_force_jets

end RieszChaos.ProofsB
