module
public import RieszChaos.ProofsB.Mid.MidPhysicalE2Parts
public import RieszChaos.ProofsB.Mid.MidTripleNormScale
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- Exact D'A component of the physical shifted density, normalized
as in the already checked N8 force theorem. -/
theorem mid_E2_DA_eval {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (sc : MidScales) (s : ℝ) (X : Config N) :
    let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
    let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
    let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
    let D1 (i k : Phase) := fderiv ℝ (fun v : Pos=>A (i.1,v) k) i.2
    let D2 (i k : Phase) := fderiv ℝ (fun v : Pos=>A i (k.1,v)) k.2
    let Δ (i : Fin N) := rieszAcceleration α X i-rieszField α f s (position (X i))
    midPhysicalE2Part α T f Φ χ sc s 3 X=((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      g ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j) (D1 (X i) (X k) (Δ i)+D2 (X i) (X k) (Δ k))) := by
  intro p g A D1 D2 Δ
  unfold midPhysicalE2Part midShiftedDensityParts
  change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*g ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)
    (D1 (X i) (X k) (Δ i)+D2 (X i) (X k) (Δ k)))=_
  rw [mid_triple_sum_scale]
  ring
end RieszChaos.ProofsB
