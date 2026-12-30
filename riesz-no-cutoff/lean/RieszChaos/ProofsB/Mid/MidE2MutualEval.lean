module
public import RieszChaos.ProofsB.Mid.MidE2SmallEval
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- Exact shifted soft outer mutual-force component, including its
normalization. -/
theorem mid_E2_mutual_eval {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (sc : MidScales) (s : ℝ) (X : Config N) :
    let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
    let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
    let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
    let U (i k : Phase) := regularisedKernel α χ (sc.B N) (position i-position k)
    let V (i j k : Phase) := (g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j) (U i k)
    midPhysicalE2Part α T f Φ χ sc s 8 X=((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (X i) (X j) (X k)) := by
  intro p g A U V
  unfold midPhysicalE2Part midShiftedDensityParts
  change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*V (X i) (X j) (X k))=_
  rw [mid_triple_sum_scale]
  ring
end RieszChaos.ProofsB
