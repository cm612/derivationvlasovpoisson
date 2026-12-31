module

public import RieszChaos.ProofsB.SignCore.SgePathBudget
public import RieszChaos.ProofsB.SignCore.SgePathScale
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

@[expose] public section

open Finset

namespace RieszChaos.ProofsB

open G

/-- A common update constant through order `J`, obtained by summing the
ordered-partition constants. It is independent of the number of labels. -/
noncomputable def sgePathStepConstant (J : ℕ) (A B C D : ℝ) : ℝ :=
  2 + ∑ j ∈ range (J+1), (Fintype.card (OrderedFinpartition j) : ℝ) *
    (A * B^j) * ((2*C)^j * D * C)

theorem sge_path_step_constant_pos (J : ℕ) {A B C D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    1 ≤ sgePathStepConstant J A B C D := by
  unfold sgePathStepConstant
  exact (by norm_num : (1 : ℝ) ≤ 2).trans (le_add_of_nonneg_right
    (sum_nonneg fun j _ => by positivity))

theorem sge_path_step_constant_le (e : SgePathStep) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N j J : ℕ} (hN : 1 ≤ N) (hj : j ≤ J) {A B C D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    2 + (Fintype.card (OrderedFinpartition j) : ℝ) *
      ((A * e.outputScale row N) * B^j) * ((2*C)^j * D * C) ≤
        e.outputScale row N * sgePathStepConstant J A B C D := by
  have hOut : 1 ≤ e.outputScale row N := by
    cases e
    · exact le_rfl
    · exact Real.one_le_rpow (by exact_mod_cast hN)
        (by unfold predictionKappa; linarith [predictionA1_pos row hrow])
    · exact le_rfl
  let F (j : ℕ) := (Fintype.card (OrderedFinpartition j) : ℝ) * (A * B^j) * ((2*C)^j * D * C)
  have hF : F j ≤ ∑ i ∈ range (J+1), F i :=
    single_le_sum (fun i _ => by dsimp [F]; positivity) (mem_range.mpr (by omega))
  have htwo : (2 : ℝ) ≤ e.outputScale row N * 2 := le_mul_of_one_le_left (by norm_num) hOut
  calc
    _ = 2 + e.outputScale row N * F j := by dsimp [F]; ring
    _ ≤ e.outputScale row N * 2 + e.outputScale row N * (∑ i ∈ range (J+1), F i) :=
      add_le_add htwo (mul_le_mul_of_nonneg_left hF (zero_le_one.trans hOut))
    _ = _ := by rw [← mul_add]; rfl

#print axioms sge_path_step_constant_pos
#print axioms sge_path_step_constant_le

end RieszChaos.ProofsB
