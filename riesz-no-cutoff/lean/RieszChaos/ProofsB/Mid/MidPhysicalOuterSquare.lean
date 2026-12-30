module
public import RieszChaos.ProofsB.Mid.MidPhysicalComplement
public import RieszChaos.ProofsB.Mid.MidRawL2Bound
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs MeasureTheory
/-- Unfold the actual complementary outer second moment only once,
so later quantitative estimates need not elaborate physical
derivatives inside the integral. -/
theorem mid_physical_outer_square_eq {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (a : MidScales) (s : ℝ) (sourceJ : Bool) :
    let p := shlP T (a.h N) α χ (a.r N) f Φ s
    let g (i j : Phase) := midRieszCLM (midMarkedGradient p sourceJ i j)
    let A := n2A α f χ (a.B N) (a.c N) (a.nu N) (a.L N) s Φ
    let F := midOuterForce α (a.e N) (vlasovMeasure f s)
    (∫ X : Config N,(midPhysicalComplementOuter α T f Φ χ a s sourceJ X)^2 ∂(productLaw f s N))=
      ∫ X : Config N,(((N:ℝ)^2)⁻¹*(∑ q : Fin 4→Fin N,beTuple (fun z=>midOuterKernel N A g F sourceJ (z 0) (z 1) (z 2) (z 3)) q X))^2
        ∂(Measure.pi fun _ : Fin N=>vlasovMeasure f s) := rfl
end RieszChaos.ProofsB
