module
public import RieszChaos.ProofsB.Mid.MidPhysicalE2Parts
public import RieszChaos.ProofsB.Mid.MidTripleNormScale
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
/-- Evaluation of the two actual small-force components, with
the N^-2 normalization made explicit. -/
theorem mid_E2_small_eval {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (sc : MidScales) (s : ℝ) (X : Config N) :
    let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
    let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
    let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
    let U₁ (i k : Phase) := χ (‖i.1-k.1‖/sc.c N)•rieszKernel α (i.1-k.1)
    let U₂ (i k : Phase) := χ (‖i.2-k.2‖/sc.nu N)•midAnnulusSpace α χ (sc.c N) (sc.B N) (i.1-k.1)
    let V (U : Phase→Phase→Pos) (i j k : Phase) := (g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j) (U i k)
    midPhysicalE2Part α T f Φ χ sc s 9 X=((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V U₁ (X i) (X j) (X k)) ∧
    midPhysicalE2Part α T f Φ χ sc s 10 X=((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V U₂ (X i) (X j) (X k)) := by
  intro p g A U₁ U₂ V
  constructor
  · unfold midPhysicalE2Part midShiftedDensityParts
    change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*V U₁ (X i) (X j) (X k))=_
    rw [mid_triple_sum_scale]
    ring
  · unfold midPhysicalE2Part midShiftedDensityParts
    change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*V U₂ (X i) (X j) (X k))=_
    rw [mid_triple_sum_scale]
    ring
/-- Evaluation of the actual shifted mean impulse term. -/
theorem mid_E2_U_eval {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (sc : MidScales) (s : ℝ) (X : Config N) :
    let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
    let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
    let U (i k : Phase) := (sc.L N)⁻¹•n2LU α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ i k
    midPhysicalE2Part α T f Φ χ sc s 2 X=((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      fderiv ℝ (fun v : Pos=>p ((X i).1,v) (X j)) ((X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (U (X i) (X k))) := by
  intro p A U
  unfold midPhysicalE2Part midShiftedDensityParts
  change (N:ℝ)⁻¹*midTripleSum (fun i j k=>(N:ℝ)⁻¹*
    fderiv ℝ (fun v : Pos=>p ((X i).1,v) (X j)) ((X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (U (X i) (X k)))=_
  rw [mid_triple_sum_scale]
  ring
end RieszChaos.ProofsB
