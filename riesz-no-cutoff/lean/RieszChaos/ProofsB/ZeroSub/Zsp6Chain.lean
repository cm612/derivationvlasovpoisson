module
public import RieszChaos.Proofs.BeIdentityB
@[expose] public section
open MeasureTheory Set Filter Topology
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs
/-- Chain rule for a pulled-back two-point kernel along a `C¹` flow. -/
theorem zsp6_chain {P0 : Phase → Phase → ℝ}
    (hP : ContDiff ℝ 1 (fun p : Phase × Phase => P0 p.1 p.2)) {Ψ : Phase → Phase}
    (hΨ : ContDiff ℝ 1 Ψ) (x x' v v' : Phase) :
    fderiv ℝ (fun p : Phase × Phase => P0 (Ψ p.1) (Ψ p.2)) (x, x') (v, v') =
      fderiv ℝ (fun q : Phase × Phase => P0 q.1 q.2) (Ψ x, Ψ x')
        (fderiv ℝ Ψ x v, fderiv ℝ Ψ x' v') := by
  have hdiff : ∀ y, DifferentiableAt ℝ Ψ y := fun y => (hΨ.differentiable (by norm_num)) y
  have hG1 : HasFDerivAt (fun p : Phase × Phase => Ψ p.1)
      ((fderiv ℝ Ψ x).comp (ContinuousLinearMap.fst ℝ Phase Phase)) (x, x') :=
    HasFDerivAt.comp (g := Ψ) (f := Prod.fst) (x, x') (hdiff x).hasFDerivAt hasFDerivAt_fst
  have hG2 : HasFDerivAt (fun p : Phase × Phase => Ψ p.2)
      ((fderiv ℝ Ψ x').comp (ContinuousLinearMap.snd ℝ Phase Phase)) (x, x') :=
    HasFDerivAt.comp (g := Ψ) (f := Prod.snd) (x, x') (hdiff x').hasFDerivAt hasFDerivAt_snd
  have hG := hG1.prodMk hG2
  have hPd : HasFDerivAt (fun q : Phase × Phase => P0 q.1 q.2)
      (fderiv ℝ (fun q : Phase × Phase => P0 q.1 q.2) (Ψ x, Ψ x')) (Ψ x, Ψ x') :=
    ((hP.differentiable (by norm_num)) _).hasFDerivAt
  have hc : HasFDerivAt (fun p : Phase × Phase => P0 (Ψ p.1) (Ψ p.2))
      ((fderiv ℝ (fun q : Phase × Phase => P0 q.1 q.2) (Ψ x, Ψ x')).comp
        (((fderiv ℝ Ψ x).comp (ContinuousLinearMap.fst ℝ Phase Phase)).prod
          ((fderiv ℝ Ψ x').comp (ContinuousLinearMap.snd ℝ Phase Phase))))
      (x, x') := by
    exact hPd.comp (x, x') hG
  rw [hc.fderiv]
  rfl

end RieszChaos.ProofsB
