module

public import RieszChaos.ProofsB.VarSup.PicardMesh
public import RieszChaos.ProofsB.VarSup.PicardWeights

@[expose] public section

namespace RieszChaos.ProofsB

open Filter VarSupPicard

set_option maxHeartbeats 200000 in
private theorem varSup_initial_mesh (L D : ℝ) (M : ℕ) (hM : 6 ≤ M)
    {p : VarSupParams} (hp : VarSupBox varSupEll D p) :
    ∃ (C : ℕ → ℝ) (n : ℕ),
      PerturbInput M (2 ^ n) (varSupEll n) (2 * varSupAmplitude D n) C
        (varSupBackground p n) (varSupMesh n) ∧
      PerturbDatum L (varSupBackground p n) (varSupMesh n) (p n) =
        varSupDatum L (varSupSeries p) := by
  obtain ⟨C, _, hmesh⟩ := varSup_mesh_input D M hM
  obtain ⟨n, hinput⟩ := hmesh.exists
  refine ⟨C, n, hinput p hp, ?_⟩
  simpa only [Function.update_eq_self] using varSup_mesh_datum L hp n (p n)

set_option maxHeartbeats 200000 in
/-- The full dyadic datum is smooth and all of its derivatives decay faster
than every inverse power of the phase-space bracket. -/
theorem varSup_initial_rapid (L D : ℝ) {p : VarSupParams} (hp : VarSupBox varSupEll D p) :
    ContDiff ℝ (⊤ : ℕ∞) (varSupDatum L (varSupSeries p)) ∧
      ∀ j k : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ i ≤ j, ∀ z,
        japaneseBracket z ^ k * ‖iteratedFDeriv ℝ i (varSupDatum L (varSupSeries p)) z‖ ≤ A := by
  constructor
  · apply contDiff_infty.mpr
    intro j
    obtain ⟨C, n, hinput, heq⟩ := varSup_initial_mesh L D (max 6 j) (le_max_left _ _) hp
    rw [← heq]
    exact (perturb_contDiff hinput (p n) L).of_le (by
      exact_mod_cast (show j ≤ max 6 j + 10 by omega))
  · intro j k
    obtain ⟨C, n, hinput, heq⟩ := varSup_initial_mesh L D (max 6 j) (le_max_left _ _) hp
    obtain ⟨A, hA, hbound⟩ := uncut_initial_ladder (max 6 j) C L k
    let a := 2 * varSupAmplitude D n
    have hdouble : p n ∈ doubledParameterBox a (varSupEll n) := by
      intro i
      have hi := hp n i
      change |p n i| ≤ 2 * a
      dsimp [a]
      linarith [varSup_amplitude_pos D n]
    have hres : p n ∈ ReserveBox a (varSupEll n) 0 :=
      reserve_antitone hinput.a_pos _ (by decide : 0 ≤ 3)
        (doubled_subset_reserve hinput.a_pos _ hdouble)
    refine ⟨A, hA, fun i hi z => ?_⟩
    rw [← heq]
    exact hbound _ _ _ _ _ hinput (p n) hres i (by omega) z

end RieszChaos.ProofsB
