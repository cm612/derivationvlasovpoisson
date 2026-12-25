module
public import ChaosF.Section7.SignedDefs
public import ChaosF.Section7.Proofs.CurShiftExponents
public import RepulsiveChaos.Step.Rest.Scales

@[expose] public section
namespace ChaosF.Proofs
open S7 S6 Filter

theorem cur_scales_exact {N : ℕ} (hN : 2≤N) (L : Restart N) (hI : L.InnerL) :
    rCur L=(N:ℝ)^(-381060*eta) ∧ dCur L=(N:ℝ)^(-759640*eta) := by
  unfold dCur rCur dPlus
  rw [hI.1]
  exact cur_exponents hN

/-- For a current-step frozen translation, its whole positional
size is below the coarse radius and its speed perturbation
below a quarter of the fast threshold, including all logarithms. -/
theorem cur_shift_small (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→∀ L : Restart N,L.InnerL→
      0<L.I.h ∧ 0<dCur L ∧
      C*logScale N^m*dCur L≤scRf N ∧
      C*logScale N^m*dCur L≤L.I.h*scBf N/4 := by
  obtain ⟨N₀,hN₀⟩ := cur_shift_exponents C m
  refine ⟨N₀,?_⟩
  intro N hNN hN L hI
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hr,hd⟩ := cur_scales_exact hN L hI
  obtain ⟨h₁,h₂⟩ := hN₀ N hNN hN
  rw [hd,hI.1]
  exact ⟨Real.rpow_pos_of_pos hn _,Real.rpow_pos_of_pos hn _,h₁,h₂⟩

end ChaosF.Proofs
