module
public import RieszChaos.Proofs.PosteriorLocalFit
public import RieszChaos.Proofs.PosteriorLikelihoodMeasurable

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set Matrix
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

theorem product_local_fit {ell k : ℕ}
    (g : ParameterSpace ell → Phase → ℝ) (a Cstar : ℝ) (m : ℕ) (ha : 0<a)
    (hCs : 0<Cstar) (hp : ∀ η∈doubledParameterBox a ell, IsPositiveProbabilityDensity (g η))
    (hder : paramLogDerivativeBound g a m Cstar) (Z : Config k)
    (B : Euc ell → Mat ell) (o x : Euc ell) (d b : ℝ) (hd : 0<d) (hb : 0<b)
    (hx : x∈cube o (d-b)) (hsub : cube o d ⊆ doubledParameterBox a ell)
    (c C N G K ε δ : ℝ) (hc : 0<c) (hC : 0<C) (hN : 0<N) (hG : 0≤G) (hK : 0≤K)
    (hBt : (B o).transpose=B o) (hB : matrixSpectralBounds c C (B o))
    (hgood : goodError (doubledParameterBox a ell) (fun η (_ : Unit) => Real.log (productDensity (g η) Z)) B N x ()≤G)
    (hvar : N*‖B o-B x‖≤K*(ell:ℝ)^2*d)
    (hthird : (k:ℝ)*Cstar*(m:ℝ)^27≤K)
    (htrim : G/(N*c)≤b/2)
    (hε : 6*(G+K*(ell:ℝ)^2*d)*(ell:ℝ)*d^2≤ε)
    (hδ : δ≤1-(ell:ℝ)*(N*c)⁻¹/(b/2)^2) (hδpos : 0<δ) :
    ∃ z, LocalGaussianFit (cube o d)
      (fun η => ENNReal.ofReal (productDensity (g η) Z)) (N • B o) z
      (ENNReal.ofReal (Real.exp ε)) (ENNReal.ofReal δ) := by
  let l := fun η => Real.log (productDensity (g η) Z)
  have hl : ContDiffOn ℝ 3 l (doubledParameterBox a ell) := productLog_contDiff g a hp hder.1 Z
  have hx' : x∈cube o d := fun i => (hx i).trans (sub_le_self _ hb.le)
  obtain ⟨hgrad,hhess⟩ := local_good_hessian a o d ha hd hsub l hl x hx' (B o) (B x) N G
    ‖B o-B x‖ hN.le hgood le_rfl
  obtain ⟨z,hfit⟩ := localGaussianFit_of_good o x d b hd hb hx l (hl.mono hsub) (B o) c C N G K ε δ hc hC hN hG hK hBt hB hgrad
    (hhess.trans (by linarith))
    (fun η hη i j k => (productLog_local_third g a Cstar m ha hp hder Z o d hd hsub η hη
      (fun r => if r=0 then i else if r=1 then j else k)).trans hthird)
    htrim hε hδ hδpos
  refine ⟨z,hfit.congr ?_⟩
  intro η hη
  change ENNReal.ofReal (productDensity (g η) Z)=ENNReal.ofReal (Real.exp (Real.log (productDensity (g η) Z)))
  rw [Real.exp_log (productDensity_positive g a hp η (hsub hη) Z)]

end RieszChaos.Proofs
