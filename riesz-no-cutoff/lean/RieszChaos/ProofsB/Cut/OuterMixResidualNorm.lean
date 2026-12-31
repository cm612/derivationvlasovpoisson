module
public import RieszChaos.ProofsB.Cut.OuterMixForceSum
public import RieszChaos.ProofsB.Cut.OuterMixResidual
public import RieszChaos.ProofsB.Cut.CoulMixtureMidpoint

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter

theorem cut_outer_mix_residual_norm (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {N : ℕ} (hn : 1 ≤ N)
    {a r h s A B : ℝ} (hp : 0 < a) (har : a ≤ r) (hh : 0 < h) (hs : s ∈ Icc 0 D.T)
    (hav : let V := pairKernelAverage (N:=N) (cut_outer_soft_mean D N a r h s)
      Integrable (mshPClamp (N:=N) D.T h (bKernel (cut_outer_soft_pair D N a r)) D.flow.Φ s)
        (productLaw (D.F N) s N) ∧
      Integrable V (productLaw (D.F N) s N) ∧ configL1Norm (D.F N) s V ≤ A)
    (hforce : let Y := cut_outer_force_sum (N:=N) D.α (cut_outer_soft_g D N a r h s) (rieszField D.α D.g s)
      Integrable Y (productLaw (D.F N) s N) ∧ configL1Norm (D.F N) s Y ≤ B) :
    let Q := bKernel (cut_outer_soft_pair D N a r)
    let P := mshPClamp (N:=N) D.T h Q D.flow.Φ
    MicroIntegrable D.T (D.F N) (D.S N) P Q s ∧
    configL1Norm (D.F N) s (fun Z =>
      particleTransportDerivative D.T (D.S N) P s Z + pairKernelAverage (Q s) Z) ≤ A+B := by
  intro Q P
  let V := pairKernelAverage (N:=N) (cut_outer_soft_mean D N a r h s)
  let Y := cut_outer_force_sum (N:=N) D.α (cut_outer_soft_g D N a r h s) (rieszField D.α D.g s)
  let R := fun Z => particleTransportDerivative D.T (D.S N) P s Z + pairKernelAverage (Q s) Z
  have he : R =ᵐ[productLaw (D.F N) s N] fun Z => V Z + Y Z := by
    filter_upwards [cut_coul_ae_collisionFree (D.meas N hn s (profileTimeInterval_subset hs)) N]
      with Z hZ
    exact cut_outer_soft_residual D hm ha hn hp har hh hs hZ
  obtain ⟨hi,hb⟩ := cut_outer_add_bound hav.2 hforce
  refine ⟨⟨hav.1,hi.congr he.symm⟩,le_trans ?_ hb⟩
  exact le_of_eq (integral_congr_ae (he.mono fun Z hz => congrArg abs hz))

end RieszChaos.ProofsB
