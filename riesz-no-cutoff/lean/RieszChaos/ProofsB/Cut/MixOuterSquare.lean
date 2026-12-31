module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel

/-! # The square of the outer complementary force for a general symbol -/

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory

/-- The second moment of the outer complementary force, written with the tuple statistic. -/
theorem cut_mix_outer_square_eq {N : ℕ} (D : CutTrial) (a : MidScales) (s : ℝ) (sourceJ : Bool) :
    let p := cut_mix_p D (a.h N) (a.r N) N s
    let g (i j : Phase) := midRieszCLM (midMarkedGradient p sourceJ i j)
    let A := n2A D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ
    let F := midOuterForce D.α (a.e N) (vlasovMeasure (D.F N) s)
    (∫ X : Config N, (cut_mix_ComplementOuter D a s sourceJ X)^2 ∂(productLaw (D.F N) s N)) =
      ∫ X : Config N, (((N:ℝ)^2)⁻¹*(∑ q : Fin 4→Fin N,
        beTuple (fun z=>midOuterKernel N A g F sourceJ (z 0) (z 1) (z 2) (z 3)) q X))^2
        ∂(Measure.pi fun _ : Fin N=>vlasovMeasure (D.F N) s) := rfl

end RieszChaos.ProofsB
