module
public import RieszChaos.ProofsB.Mid.MidShiftedSumParts
public import RieszChaos.ProofsB.Mid.MidShiftedResidualActualMeas
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
/-- The actual normalized eleven shifted residual components, at
the unclamped physical time. No arbitrary coefficient kernels. -/
noncomputable def midPhysicalE2Part {N : ℕ} (α T : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) (sc : MidScales)
    (s : ℝ) (m : Fin 11) (X : Config N) : ℝ :=
  let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
  let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
  let F := micTriDrift T (sc.h N) (shellSymmetrisedKernel α χ (sc.r N) f) Φ s
  let U (i k : Phase) := (sc.L N)⁻¹•n2LU α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ i k
  (N:ℝ)⁻¹*midTripleSum (fun i j k=>midShiftedDensityParts α (sc.c N) (sc.B N) (sc.nu N) χ f s p A F U X i j k m)
/-- Exact physical density assembly on each fixed admissible scale. -/
theorem mid_physical_E2_parts_eq {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {sc : MidScales} (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s∈Icc (0:ℝ) T) (X : Config N) :
    midPhysicalE2Density α T f Φ χ sc s X=∑ m : Fin 11,midPhysicalE2Part α T f Φ χ sc s m X := by
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  have he : midAClamped α T χ (sc.c N) (sc.B N) (sc.nu N) (sc.L N) f Φ s=
      n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ :=
    funext fun i=>funext fun k=>mid_A_clamped_eq_N2 hα.1 hb hframe hχ hc hcB hν hL hL1 hs i k
  unfold midPhysicalE2Density midPhysicalE2Part
  rw [he]
  exact mid_shifted_sum_parts hframe hc hcB hs' _ _ _ _ X
end RieszChaos.ProofsB
