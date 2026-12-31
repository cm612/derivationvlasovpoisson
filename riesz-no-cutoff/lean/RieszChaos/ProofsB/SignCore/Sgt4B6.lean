module

public import RieszChaos.ProofsB.SignCore.Sgt4B5
public import RieszChaos.ProofsB.SignCore.Sgt4Defs
public import RieszChaos.ProofsB.Cut.PathTrial
public import RieszChaos.ProofsB.Cut.PathBallistic
public import RieszChaos.ProofsB.Cut.TriMarked

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- The relative independent position stays within `(1+K) (P+V)` for offsets in `[0,1]`. -/
theorem sgt4b_growth {Φ : ℝ → ℝ → Phase → Phase} {s K0 P V : ℝ} (hK0 : 0 ≤ K0)
    (hrem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z z' : Phase,
      ‖(position (independentPath Φ s u z) - position (independentPath Φ s u z')) -
        (position z - position z' + u • (velocity z - velocity z'))‖ ≤
        K0 * (u ^ 2 * ‖position z - position z'‖ + u ^ 3 * ‖velocity z - velocity z'‖))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (z z' : Phase)
    (hP : ‖position z - position z'‖ ≤ P) (hV : ‖velocity z - velocity z'‖ ≤ V) :
    ‖position (independentRel Φ s u z z')‖ ≤ (1 + K0) * (P + V) := by
  have hY : position (independentRel Φ s u z z') =
      position (independentPath Φ s u z) - position (independentPath Φ s u z') := rfl
  set P0 := position z - position z' with hP0
  set V0 := velocity z - velocity z' with hV0
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 := hu.2
  have hp : ‖P0‖ ≤ P := hP
  have hv : ‖V0‖ ≤ V := hV
  have hrem' := hrem u hu z z'
  rw [← hP0, ← hV0] at hrem'
  have hsplit : ‖position (independentRel Φ s u z z')‖ ≤
      ‖(position (independentPath Φ s u z) - position (independentPath Φ s u z')) -
        (P0 + u • V0)‖ + ‖P0 + u • V0‖ := by
    rw [hY]
    calc ‖position (independentPath Φ s u z) - position (independentPath Φ s u z')‖
        = ‖((position (independentPath Φ s u z) - position (independentPath Φ s u z')) -
          (P0 + u • V0)) + (P0 + u • V0)‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hnsmul : ‖u • V0‖ = u * ‖V0‖ := by
    rw [norm_smul, Real.norm_of_nonneg hu0]
  have hPV : ‖P0 + u • V0‖ ≤ ‖P0‖ + u * ‖V0‖ := by
    calc ‖P0 + u • V0‖ ≤ ‖P0‖ + ‖u • V0‖ := norm_add_le _ _
      _ = ‖P0‖ + u * ‖V0‖ := by rw [hnsmul]
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hu3 : u ^ 3 ≤ 1 := by nlinarith
  have hK : 0 ≤ K0 := hK0
  have h1 : K0 * (u ^ 2 * ‖P0‖ + u ^ 3 * ‖V0‖) ≤ K0 * (‖P0‖ + ‖V0‖) := by
    apply mul_le_mul_of_nonneg_left _ hK
    nlinarith [norm_nonneg P0, norm_nonneg V0]
  have h2 : u * ‖V0‖ ≤ ‖V0‖ := by nlinarith [norm_nonneg V0]
  have hpP : ‖P0‖ + ‖V0‖ ≤ P + V := by linarith
  have h3 : ‖(position (independentPath Φ s u z) - position (independentPath Φ s u z')) -
        (P0 + u • V0)‖ ≤ K0 * (‖P0‖ + ‖V0‖) := by
    refine hrem'.trans ?_
    have hb : u ^ 2 * ‖P0‖ + u ^ 3 * ‖V0‖ ≤ ‖P0‖ + ‖V0‖ := by
      nlinarith [norm_nonneg P0, norm_nonneg V0]
    exact mul_le_mul_of_nonneg_left hb hK
  have hfinal : ‖position (independentRel Φ s u z z')‖ ≤ K0 * (P + V) + (P + V) := by
    have : ‖position (independentRel Φ s u z z')‖ ≤ K0 * (‖P0‖ + ‖V0‖) + (‖P0‖ + ‖V0‖) := by
      linarith
    nlinarith [norm_nonneg P0, norm_nonneg V0]
  nlinarith

end RieszChaos.ProofsB
