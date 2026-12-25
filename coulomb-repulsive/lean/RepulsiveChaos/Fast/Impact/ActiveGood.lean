module
public import RepulsiveChaos.Fast.PassageDefs
public import RepulsiveChaos.Fast.Impact.CrossNorm

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

noncomputable def activeGoodDurationENN {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c τ : ℝ) (i j : Fin n) : ℝ≥0∞ := by
  classical
  exact ∑' e : ℝ × ℝ, if i ≠ j ∧ retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧
    fastExteriorGood a H c i j e ∧ τ ∈ Ioo e.1 e.2 then ENNReal.ofReal (e.2-e.1) else 0

/-- P6.4': good duration is bounded by the full fast duration. -/
theorem activeGood_le {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) (i j : Fin n) :
    activeGoodDurationENN p a H s rho c τ i j ≤ activeFastDurationENN p a H s rho c τ i j := by
  classical
  unfold activeGoodDurationENN activeFastDurationENN
  apply ENNReal.tsum_le_tsum
  intro e
  split
  · rename_i h
    rw [if_pos ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩]
  · exact zero_le

noncomputable def forceDirPart {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c : ℝ)
    (pred : ℝ → Fin n → Fin n → Prop) (τ : ℝ) : ℝ≥0∞ := by
  classical
  exact ENNReal.ofReal (ell p H) * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    activeGoodDurationENN p a H s rho c τ i j *
      ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ pred τ i l),
        ENNReal.ofReal (scaledForce p a H τ i l *
          crossNorm (fastDirection a H τ i j) (scaledN a H τ i l))

theorem forceDirPart_mono {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ)
    (P Q : ℝ → Fin n → Fin n → Prop) (hPQ : ∀ i l, P τ i l → Q τ i l) :
    forceDirPart p a H s rho c P τ ≤ forceDirPart p a H s rho c Q τ := by
  classical
  unfold forceDirPart
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_right
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro l hl
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hl ⊢
    exact ⟨hl.1,hPQ _ _ hl.2⟩
  · intro _ _ _
    exact zero_le

/-- P6.11: the three source regions cover the whole sum. -/
theorem forceDirPart_cover {n : ℕ} (p : StressParams) (a : StressPaths n) (H s rho c τ : ℝ) :
    forceDirPart p a H s rho c (fun _ _ _ => True) τ ≤
      forceDirPart p a H s rho c (fun τ i l => scaledR a H τ i l < (p.N : ℝ)⁻¹) τ +
      forceDirPart p a H s rho c (fun τ i l => 1 < ‖scaledW a H τ i l‖) τ +
      forceDirPart p a H s rho c
        (fun τ i l => (1 / (p.N : ℝ) ≤ scaledR a H τ i l ∧ scaledR a H τ i l < 1 ∨
              1 ≤ scaledR a H τ i l) ∧ ‖scaledW a H τ i l‖ ≤ 1) τ := by
  classical
  unfold forceDirPart
  simp only [← mul_add,← Finset.sum_add_distrib]
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_right
  simp only [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l hl
  by_cases hil : l=i
  · simp [hil]
  · by_cases hn : scaledR a H τ i l < (p.N:ℝ)⁻¹
    · simp [hil,hn]; exact le_add_right (le_add_right le_rfl)
    · by_cases hf : 1 < ‖scaledW a H τ i l‖
      · simp [hil,hf,hn]
      · have hR : 1 / (p.N:ℝ) ≤ scaledR a H τ i l := by simpa [one_div] using le_of_not_gt hn
        have hw : ‖scaledW a H τ i l‖ ≤ 1 := le_of_not_gt hf
        have hcover : (1 / (p.N:ℝ) ≤ scaledR a H τ i l ∧ scaledR a H τ i l < 1 ∨ 1 ≤ scaledR a H τ i l) := by
          rcases lt_or_ge (scaledR a H τ i l) 1 with h|h
          · exact Or.inl ⟨hR,h⟩
          · exact Or.inr h
        simp [hil,hn,hf,show (p.N:ℝ)⁻¹ ≤ scaledR a H τ i l ∧ scaledR a H τ i l < 1 ∨ 1 ≤ scaledR a H τ i l by simpa [one_div] using hcover,hw]

end RepulsiveChaos
