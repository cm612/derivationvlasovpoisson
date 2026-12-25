module
public import ChaosF.Section7.Proofs.SignedIncrGateDen
public import ChaosF.Section6.Proofs.PairCap

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped NNReal

/-- Positive actual selection puts both endpoint predictors in their
uncapped branches, with equality for the full phase correction. -/
theorem signed_incr_gate_both_raw {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ)
    (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok) {K : ℝ≥0}
    (hLip : LipschitzWith K F.P.φ) (S : Finset (Fin N)) (hS : F.Coarse s Zh A Λ S)
    (i j : Fin N) (hi : i∈S) (hj : j∈S) (hΛ : 0≤Λ) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hξ : ∀ k, ‖ξ k‖ ≤ 1) (hR : 0< scRf N) (hτ : 0< scTau N)
    (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
    (hVU : scYv N ≤ scUv N)
    (hm : 0 < F.mult s (shift Zh ξ) i j)
    (hsmall : let B := max 0 (Bs 0); let C := 500*max 0 (Bs 1)+168*(K:ℝ)*B
      gz 1 N*(2*gz (-3) N+(15625000+2000*B+250000*C)*Λ/gz 2 N+4*Cf*scTau N^2) ≤ 1) :
    let Z := shift Zh ξ
    F.den s Z i j=1 ∧ F.den s Z j i=1 ∧
      ∀ t, F.dz s Z i j t =
        (F.path s Z i t+F.corr s Z i j t)-(F.path s Z j t+F.corr s Z j i t) := by
  dsimp only
  have hm' : 0 < F.mult s (shift Zh ξ) j i := by
    rw [cap_mult_symm]
    exact hm
  have hi' := (signed_incr_gate_den s Zh ξ P Bs T pad Cf cf A Λ h hP hLip S hS i j hi hΛ
    hexp hξ hR hτ hf hy hu hVU hm hsmall).1
  have hj' := (signed_incr_gate_den s Zh ξ P Bs T pad Cf cf A Λ h hP hLip S hS j i hj hΛ
    hexp hξ hR hτ hf hy hu hVU hm' hsmall).1
  refine ⟨hi',hj',fun t => ?_⟩
  unfold Pred.dz Pred.pred
  rw [hi',hj']
  simp

end ChaosF.S7
