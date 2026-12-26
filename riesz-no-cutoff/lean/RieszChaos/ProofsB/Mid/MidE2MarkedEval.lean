module
public import RieszChaos.ProofsB.Mid.MidPhysicalE2Parts
public import RieszChaos.ProofsB.Mid.MidTripleNormScale
public import RieszChaos.ProofsB.Mid.MidShiftedTripleFacts
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- The true marked force including the exact missing means. -/
noncomputable def midMarkedForce (α : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ) (sc : MidScales) (N : ℕ) (s : ℝ) (sourceJ : Bool)
    (i j k : Phase) : Pos :=
  if sourceJ then rieszKernel α (position j-position i)+rieszKernel α (position j-position k)-3•rieszField α f s (position j)
  else rieszKernel α (position i-position j)-3•rieszField α f s (position i)+∫ y,midAnnulusRaw α χ (sc.c N) (sc.B N) (sc.nu N) i y ∂(vlasovMeasure f s)
/-- The exact derivative before and after translating the first
velocity, for either force-observation mark. -/
noncomputable def midMarkedGradient (p : Phase → Phase → ℝ) (sourceJ : Bool) (i j : Phase) : Pos →L[ℝ]ℝ :=
  if sourceJ then fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2 else fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
/-- Evaluation of physical parts 6 and 7 in the checked N8
marked-difference form. -/
theorem mid_E2_marked_eval {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (sc : MidScales) (s : ℝ) (sourceJ : Bool) (X : Config N) :
    let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
    let g := midMarkedGradient p sourceJ
    let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
    let U := midMarkedForce α χ f sc N s sourceJ
    midPhysicalE2Part α T f Φ χ sc s (if sourceJ then 7 else 6) X=
      ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midShiftedEval N A g U true (X i) (X j) (X k)) := by
  intro p g A U
  cases sourceJ
  · unfold midPhysicalE2Part midShiftedDensityParts
    change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*midShiftedEval N A g U true (X i) (X j) (X k))=_
    rw [mid_triple_sum_scale]
    ring
  · unfold midPhysicalE2Part midShiftedDensityParts
    change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*midShiftedEval N A g U true (X i) (X j) (X k))=_
    rw [mid_triple_sum_scale]
    ring
end RieszChaos.ProofsB
