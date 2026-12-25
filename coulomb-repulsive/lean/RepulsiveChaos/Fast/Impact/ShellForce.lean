module
public import RepulsiveChaos.Fast.Impact.ShellSpecialize
public import RepulsiveChaos.Fast.Impact.TripleShell

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem shell_force_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n) (hp : p.Valid)
    (H s rho c τ C W : ℝ) (hC : 1 ≤ C) (hW : 0 ≤ W)
    (pred : ℝ → Fin n → Fin n → Prop)
    (hgeom : ∀ i j, 0 < goodDuration p a H s rho c τ i j →
      1/(C*goodDuration p a H s rho c τ i j) ≤ ‖scaledW a H τ i j‖)
    (hshell : ∀ i l, l ≠ i → pred τ i l → 0 < scaledR a H τ i l ∧
      Real.sqrt (scaledForce p a H τ i l/scaledR a H τ i l) ≤ W) :
    forceDirPart p a H s rho c pred τ ≤ ENNReal.ofReal (C*W) *
      (∑ i,∑ j,∑ l,ENNReal.ofReal (shellTriple p a H s rho c τ pred i j l)) := by
  have hlam := hp.2.2.2.2.2.2.2.1.le
  have hell : 0 ≤ ell p H := by unfold ell; positivity
  have hterm (i j l : Fin n) (hij : j ≠ i) (hil : l ≠ i) (hpred : pred τ i l) :
      ENNReal.ofReal (ell p H)*activeGoodDurationENN p a H s rho c τ i j*
        ENNReal.ofReal (scaledForce p a H τ i l*crossNorm (fastDirection a H τ i j) (scaledN a H τ i l)) ≤
      ENNReal.ofReal (C*W)*ENNReal.ofReal (shellTriple p a H s rho c τ pred i j l) := by
    rw [← goodDuration_ofReal]
    let d := goodDuration p a H s rho c τ i j
    have hdn : 0 ≤ d := goodDuration_nonneg p a H s rho c τ i j
    by_cases hd : 0 < d
    · obtain ⟨hr,hweight⟩ := hshell i l hil hpred
      have ht := triple_term_le p a hlam H τ C d hC hd i j l hil.symm hr (hgeom i j hd)
      unfold shellTriple
      rw [if_pos ⟨hij.symm,hil,hpred⟩,← ENNReal.ofReal_mul hell,
        ← ENNReal.ofReal_mul (mul_nonneg hell hdn),← ENNReal.ofReal_mul (mul_nonneg (by linarith) hW)]
      apply ENNReal.ofReal_le_ofReal
      unfold shellQ
      change ell p H*d*(scaledForce p a H τ i l*crossNorm (fastDirection a H τ i j) (scaledN a H τ i l)) ≤
        C*W*(ell p H*d^2*crossNorm (scaledW a H τ i j) (stressYVec p a H τ i l))
      calc
        _ = ell p H*(d*scaledForce p a H τ i l*crossNorm (fastDirection a H τ i j) (scaledN a H τ i l)) := by ring
        _ ≤ ell p H*(C*d^2*Real.sqrt (scaledForce p a H τ i l/scaledR a H τ i l)*crossNorm (scaledW a H τ i j) (stressYVec p a H τ i l)) :=
          mul_le_mul_of_nonneg_left ht hell
        _ ≤ ell p H*(C*d^2*W*crossNorm (scaledW a H τ i j) (stressYVec p a H τ i l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight (by positivity)) (crossNorm_nonneg _ _)) hell
        _ = _ := by ring
    · have hz : goodDuration p a H s rho c τ i j=0 := le_antisymm (le_of_not_gt hd) hdn
      simp [hz]
  unfold forceDirPart
  simp only [Finset.mul_sum]
  calc
    _ = ∑ i,∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ pred τ i l),
          ENNReal.ofReal (ell p H)*activeGoodDurationENN p a H s rho c τ i j*
            ENNReal.ofReal (scaledForce p a H τ i l*crossNorm (fastDirection a H τ i j) (scaledN a H τ i l)) := by
      simp only [mul_assoc]
    _ ≤ ∑ i,∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
        ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ pred τ i l),
          ENNReal.ofReal (C*W)*ENNReal.ofReal (shellTriple p a H s rho c τ pred i j l) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro l hl
      exact hterm i j l (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2.1 (Finset.mem_filter.mp hl).2.2
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)).trans ?_
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => zero_le)

end RepulsiveChaos
