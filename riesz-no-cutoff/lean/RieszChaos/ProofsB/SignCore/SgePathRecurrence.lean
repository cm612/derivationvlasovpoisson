module

public import RieszChaos.ProofsB.S5.S5DerivOneStep
public import RieszChaos.ProofsB.SignCore.SgePathKickDefs

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

/-- The actual integrated update is a free path plus the individual
contributions. Both families in each matching force may vary with the marks. -/
theorem sge_path_update_split {ι : Type*} (S : Finset ι) (Q : ι → ℝ → Pos)
    {b h u : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) (hu : 0 ≤ u) (z : Phase)
    (hcont : ∀ k ∈ S, ContinuousOn (Q k) (Icc (0 : ℝ) u)) :
    scalePhase b h (integralUpdate (fun r => ∑ k ∈ S, Q k r) z u) =
      freeScaled h u (scalePhase b h z) + ∑ k ∈ S, sgePathKick b h u (Q k) := by
  have hsum : ContinuousOn (fun r => ∑ k ∈ S, Q k r) (Icc (0 : ℝ) u) :=
    continuousOn_finsetSum S hcont
  rw [integralUpdate_eq_freeFlow_add_zero _ z hu hsum,
    scalePhase_add, scalePhase_freeFlow hb hh]
  congr 1
  exact scalePhase_integralUpdate_zero_eq_sum S Q hu hb hh hcont

theorem sge_background_succ {N : ℕ} {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n t : ℕ} {s u : ℝ} {i j p : Fin N} (Z : Config N)
    {b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) (hu : 0 ≤ u)
    (hp : p ∈ predictionIndexSet i j)
    (hcont : ∀ q ∈ (predictionIndexSet i j).erase p,
      ContinuousOn (sgePathForce α χ row N
        (if t + 1 = n then signBPrime row N else signB row N)
        (fun v => backgroundPath α χ row Φ n s N i j t p v Z)
        (fun v => backgroundPath α χ row Φ n s N i j t q v Z)) (Icc 0 u)) :
    scalePhase b h (backgroundPath α χ row Φ n s N i j (t + 1) p u Z) =
      freeScaled h u (scalePhase b h (Z p)) +
        ∑ q ∈ (predictionIndexSet i j).erase p,
          sgePathKick b h u (sgePathForce α χ row N
            (if t + 1 = n then signBPrime row N else signB row N)
            (fun v => backgroundPath α χ row Φ n s N i j t p v Z)
            (fun v => backgroundPath α χ row Φ n s N i j t q v Z)) := by
  have hp' := mem_predictionIndexSet.mp hp
  rw [backgroundPath, dite_eq_right (not_or.mpr hp')]
  simp only [Finset.smul_sum]
  exact sge_path_update_split _ _ hb hh hu _ hcont

theorem sge_tested_succ {N : ℕ} {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n t : ℕ} {s u : ℝ} {i j p : Fin N} (Z : Config N)
    {b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) (hu : 0 ≤ u)
    (hcont : ∀ q ∈ predictionIndexSet i j,
      ContinuousOn (sgePathForce α χ row N (signB row N)
        (fun v => testedPath α χ row Φ n s N i j p t v Z)
        (fun v => backgroundPath α χ row Φ n s N i j n q v Z)) (Icc 0 u)) :
    scalePhase b h (testedPath α χ row Φ n s N i j p (t + 1) u Z) =
      freeScaled h u (scalePhase b h (Z p)) +
        ∑ q ∈ predictionIndexSet i j,
          sgePathKick b h u (sgePathForce α χ row N (signB row N)
            (fun v => testedPath α χ row Φ n s N i j p t v Z)
            (fun v => backgroundPath α χ row Φ n s N i j n q v Z)) := by
  rw [testedPath]
  simp only [Finset.smul_sum]
  exact sge_path_update_split _ _ hb hh hu _ hcont

#print axioms sge_path_update_split
#print axioms sge_background_succ
#print axioms sge_tested_succ

end RieszChaos.ProofsB
