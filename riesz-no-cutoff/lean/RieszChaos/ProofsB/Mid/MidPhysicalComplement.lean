module
public import RieszChaos.ProofsB.Mid.MidE2ComplementEval
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs Set MeasureTheory Finset
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- The true grouped inner complementary force. -/
noncomputable def midPhysicalComplementInner {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (sc : MidScales) (s : ℝ) (sourceJ : Bool) (X : Config N) : ℝ :=
  let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
  let G (i j : Phase) := midRieszCLM (midMarkedGradient p sourceJ i j)
  let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
  let I := midInnerForce α (sc.e N) (vlasovMeasure f s)
  ((N:ℝ)^2)⁻¹*midTripleSum (fun i j m=>∑ k∈univ \ {i,j,m},
    ⟪G ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-G (X i) (X j),I (if sourceJ then X j else X i) (X m)⟫_ℝ)
/-- The true outer complementary force with exactly the N7 tuple
ordering. -/
noncomputable def midPhysicalComplementOuter {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (sc : MidScales) (s : ℝ) (sourceJ : Bool) (X : Config N) : ℝ :=
  let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
  let G (i j : Phase) := midRieszCLM (midMarkedGradient p sourceJ i j)
  let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
  let O := midOuterForce α (sc.e N) (vlasovMeasure f s)
  ((N:ℝ)^2)⁻¹*(∑ q : Fin 4 → Fin N,beTuple (fun z=>midOuterKernel N A G O sourceJ (z 0) (z 1) (z 2) (z 3)) q X)
/-- The physical part 4 or 5 is the sum of these two normalized
complementary terms on the same configuration. -/
theorem mid_physical_complement_eq {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (χ : ℝ → ℝ) (sc : MidScales) {s : ℝ} (hs : s∈profileTimeInterval T) (sourceJ : Bool) (X : Config N) :
    midPhysicalE2Part α T f Φ χ sc s (if sourceJ then 5 else 4) X=
      midPhysicalComplementInner α T f Φ χ sc s sourceJ X+midPhysicalComplementOuter α T f Φ χ sc s sourceJ X :=
    mid_E2_complement_eval hα hb hframe χ sc hs sourceJ X
end RieszChaos.ProofsB
