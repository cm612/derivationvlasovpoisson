module

public import ChaosF.Section9.Proofs.LngAReadyLen
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Physical equations on the long blocks of the frame -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set

lemma lngA_ready_physical {N : ℕ} (hN : 2 ≤ N) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) {Z : ℝ → Config N} (hZ : E.Solution Z)
    {te : ℝ} (hte : te ∈ Icc 0 E.T) {g : ℕ} (hg : g < nSteps (longLen E.T N) te)
    (k : ℝ) (O : Finset (Fin N)) (hO : Closed (longBlock E Z te g k O) O) :
    Physical (longBlock E Z te g k O) E.T pad E.f := by
  obtain ⟨hstart, htime, _, hlen⟩ := lngA_ready_times hE.data.T_pos hN hte hg
  let a := startOf (longLen E.T N) g
  have hshift (u : ℝ) (i : Fin N) :
      HasDerivAt (fun v => Z (a + v) i) (newtonField E.ζ E.β (Z (a + u)) i) u :=
    hasDerivAt_pi.1 ((hZ.2 (a + u)).comp_const_add a u) i
  refine ⟨hE.flow, hstart, ⟨sub_nonneg.mpr htime, hlen⟩, hE.beta, hE.cut, ?_, hO⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u _ i _ j _ hij
    exact hZ.1 (a + u) i j hij
  · intro i _ u _
    exact ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (hshift u i)).hasDerivWithinAt
  · intro i _ u _
    rw [add_zero]
    exact ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (hshift u i)).hasDerivWithinAt
  · intro i _
    exact continuousOn_const

end ChaosF.Proofs
