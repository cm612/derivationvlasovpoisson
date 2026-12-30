module

public import RieszChaos.ProofsB.Cut.AsmResidual
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
namespace RieszChaos.ProofsB

open Set
open scoped InnerProductSpace

set_option maxHeartbeats 500000 in
/-- The corrected variation of the actual raw symbol follows by moving
start time and offset in opposite directions. Their sum is constant,
so the coefficient depends only on the two predicted phase derivatives. -/
theorem cut_asm_raw_diagonal (D : CutTrial) (n : ℕ) {N : ℕ}
    (s u : ℝ) (i j : Fin N) (Z : Config N) (hsu : s + u ∈ profileTimeInterval D.T) :
    let Y := fun k => predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z
    let V := fun k => S10Corrected.testedVariationTs D.α D.T D.χ D.row D.flow.Φ n s N i j k n u Z
    let Q := fun p : Phase × Phase => cut_Q D N (s+u) p.1 p.2
    DifferentiableAt ℝ Q (Y i, Y j) →
    (∀ k ∈ ({i,j} : Finset (Fin N)),
      HasDerivAt (fun t => predictedPath D.α D.χ D.row D.flow.Φ n (s+t) N i j k
        (u-t) (D.S N t Z)) (V k) 0) →
    HasDerivAt (fun t => cut_raw D n N (s+t) i j (u-t) (D.S N t Z))
      (cut_LT D.flow (D.a N) D.χ D.row n s i j u Z) 0 := by
  intro Y V Q hQ hP
  let A (k : Fin N) (t : ℝ) := predictedPath D.α D.χ D.row D.flow.Φ n (s+t) N i j k
    (u-t) (D.S N t Z)
  let P (t : ℝ) : Phase × Phase := (A i t,A j t)
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  have hPd : HasDerivAt P (V i,V j) 0 := (hP i (by simp)).prodMk (hP j (by simp))
  have hinit : (Y i,Y j) = P 0 := by simp [Y,P,A,(D.hS N).zero]
  have hchain := HasFDerivAt.comp_hasDerivAt_of_eq 0 hQ.hasFDerivAt hPd hinit
  have hfun : (fun t => cut_raw D n N (s+t) i j (u-t) (D.S N t Z)) = Q ∘ P := by
    funext t
    unfold cut_raw cutPredictedSymbol Q P A cut_Q
    dsimp only [Function.comp_apply]
    rw [show s + t + (u - t) = s+u by ring, flowClamp_eq_of_mem hsu]
  rw [hfun]
  exact hchain

end RieszChaos.ProofsB
