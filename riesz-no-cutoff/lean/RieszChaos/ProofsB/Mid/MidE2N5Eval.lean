module
public import RieszChaos.ProofsB.Mid.MidPhysicalE2Parts
public import RieszChaos.ProofsB.Mid.MidTripleNormScale
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- Exact N5 drift difference (part 0). -/
theorem mid_E2_drift_eval {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (sc : MidScales) (s : ℝ) (X : Config N) :
    let p := micTriDrift T (sc.h N) (shellSymmetrisedKernel α χ (sc.r N) f) Φ s
    let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
    midPhysicalE2Part α T f Φ χ sc s 0 X=(N:ℝ)⁻¹*midTripleSum (fun i j k=>
      p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j)) := rfl
/-- Exact N5 spatial drift (part 1), including the sign and
normalization. -/
theorem mid_E2_spatial_eval {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (sc : MidScales) (s : ℝ) (X : Config N) :
    let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
    let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
    midPhysicalE2Part α T f Φ χ sc s 1 X= -(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      fderiv ℝ (fun x : Pos=>p (x,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)) (X i).1 (A (X i) (X k)))) := by
  intro p A
  let V (i j k : Fin N) := fderiv ℝ (fun x : Pos=>p (x,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)) (X i).1 (A (X i) (X k))
  unfold midPhysicalE2Part midShiftedDensityParts
  have he (i j k : Fin N) : -(fderiv ℝ (fun x : Pos=>p (x,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)) (X i).1 ((N:ℝ)⁻¹•A (X i) (X k)))=(-(N:ℝ)⁻¹)*V i j k := by
    unfold V
    rw [map_smul,smul_eq_mul,neg_mul]
  change (N:ℝ)⁻¹*midTripleSum (fun i j k=>-(fderiv ℝ (fun x : Pos=>p (x,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)) (X i).1 ((N:ℝ)⁻¹•A (X i) (X k))))=_
  simp_rw [he]
  rw [mid_triple_sum_scale]
  change (N:ℝ)⁻¹*(-(N:ℝ)⁻¹*midTripleSum V)=-(((N:ℝ)^2)⁻¹*midTripleSum V)
  ring
end RieszChaos.ProofsB
