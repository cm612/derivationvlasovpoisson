module
public import RepulsiveChaos.Fast.Impact.TripleShell
public import RepulsiveChaos.Stress.Pressure.Cube

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

theorem fast_scaledN_antisymm {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    scaledN a H τ j i = -scaledN a H τ i j := by
  unfold scaledN relN
  rw [pressure_relR_symm a (τ/H) j i]
  have h : relX a (τ/H) j i = -relX a (τ/H) i j := by unfold relX; abel
  rw [h,smul_neg]

theorem stressYVec_diagonal {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (i : Fin n) :
    stressYVec p a H τ i i = 0 := by simp [stressYVec]

theorem stressYVec_antisymm {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    stressYVec p a H τ j i = -stressYVec p a H τ i j := by
  by_cases h : i=j
  · subst j; simp [stressYVec]
  · simp only [stressYVec,h,Ne.symm h,if_false,pressure_scaledStress_symm p a H τ j i,
      fast_scaledN_antisymm a H τ i j,smul_neg]

theorem fast_scaledStress_nonpos {n : ℕ} (p : StressParams) (a : StressPaths n) (hlam0 : p.lam ≤ 0)
    (H τ : ℝ) (i j : Fin n) : scaledStress p a H τ i j ≤ 0 := by
  unfold scaledStress scaledForce dimForce
  have hr : 0 ≤ scaledR a H τ i j := norm_nonneg _
  exact mul_nonpos_of_nonneg_of_nonpos hr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hlam0 (ProfileFamily.nonneg _ _ _ hr)) (sq_nonneg _))

theorem stressYVec_outer {n : ℕ} (p : StressParams) (a : StressPaths n) (hl : 0 ≤ p.lam)
    (H τ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    outerMatrix (stressYVec p a H τ i j) = scaledStress p a H τ i j • outerMatrix (scaledN a H τ i j) := by
  rw [stressYVec,if_neg hij,fast_outer_smul,Real.sq_sqrt (scaledStress_nonneg hl a H τ i j)]

/-- P6.9: exact cube-local triple bound. Negative force parameters, though not
used in StressData, give zero stress vectors and are also covered. -/
theorem triple_cube_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (H τ L : ℝ) (hL : 0 ≤ L)
    (m : Finset (Fin n)) (q : Fin n → Fin n → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (hr : ∀ i ∈ m, (∑ j ∈ m, q i j) ≤ L) (hc : ∀ j ∈ m, (∑ i ∈ m, q i j) ≤ L) :
    (∑ i ∈ m, ∑ j ∈ m, ∑ l ∈ m, q i j * crossNorm (scaledW a H τ i j) (stressYVec p a H τ i l)) ≤
      12 * L * Real.sqrt (mixedTrace (cubeVel a H τ m) (cubeForce p a H τ m)) := by
  classical
  by_cases hlam : 0 ≤ p.lam
  · let E (k : Fin m.card) : Fin n := (m.orderIsoOfFin rfl k : m).val
    have hE (k : Fin m.card) : E k ∈ m := (m.orderIsoOfFin rfl k).property
    let V (k : Fin m.card) := scaledV a H τ (E k)
    let Y (i j : Fin m.card) := stressYVec p a H τ (E i) (E j)
    let Q (i j : Fin m.card) := q (E i) (E j)
    have hqr (i : Fin m.card) : ∑ j,Q i j ≤ L := by
      change ∑ j,q (E i) (E j) ≤ L
      rw [pressure_sum_enum m (fun j => q (E i) j)]
      exact hr (E i) (hE i)
    have hqc (j : Fin m.card) : ∑ i,Q i j ≤ L := by
      change ∑ i,q (E i) (E j) ≤ L
      rw [pressure_sum_enum m (fun i => q i (E j))]
      exact hc (E j) (hE j)
    have h := weighted_triple_tensor_checked V Y Q L hL
      (fun i => stressYVec_diagonal p a H τ (E i)) (fun i j => stressYVec_antisymm p a H τ (E i) (E j))
      (fun i j => hq _ _) hqr hqc
    change (∑ i : Fin m.card, ∑ j : Fin m.card, ∑ l : Fin m.card,
      q (E i) (E j)*crossNorm (scaledW a H τ (E i) (E j)) (stressYVec p a H τ (E i) (E l))) ≤
      12*L*Real.sqrt (mixedTrace
        (∑ i : Fin m.card, ∑ j ∈ Finset.Ioi i,outerMatrix (scaledW a H τ (E i) (E j)))
        (∑ i : Fin m.card, ∑ j ∈ Finset.Ioi i,outerMatrix (stressYVec p a H τ (E i) (E j)))) at h
    have hLHS : (∑ i : Fin m.card, ∑ j : Fin m.card, ∑ l : Fin m.card,
      q (E i) (E j)*crossNorm (scaledW a H τ (E i) (E j)) (stressYVec p a H τ (E i) (E l))) =
      (∑ i ∈ m, ∑ j ∈ m, ∑ l ∈ m,q i j*crossNorm (scaledW a H τ i j) (stressYVec p a H τ i l)) := by
      rw [pressure_sum_enum m (fun i => ∑ j : Fin m.card, ∑ l : Fin m.card, q i (E j)*crossNorm (scaledW a H τ i (E j)) (stressYVec p a H τ i (E l)))]
      apply Finset.sum_congr rfl
      intro i _
      rw [pressure_sum_enum m (fun j => ∑ l : Fin m.card,q i j*crossNorm (scaledW a H τ i j) (stressYVec p a H τ i (E l)))]
      apply Finset.sum_congr rfl
      intro j _
      exact pressure_sum_enum m (fun l => q i j*crossNorm (scaledW a H τ i j) (stressYVec p a H τ i l))
    rw [hLHS,pressure_pair_sum_enum m (fun i j => outerMatrix (scaledW a H τ i j)),
      pressure_pair_sum_enum m (fun i j => outerMatrix (stressYVec p a H τ i j))] at h
    have hS : (∑ i ∈ m, ∑ j ∈ m.filter (fun j => i<j),outerMatrix (stressYVec p a H τ i j)) = cubeForce p a H τ m := by
      unfold cubeForce
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j hj
      exact stressYVec_outer p a hlam H τ (ne_of_lt (Finset.mem_filter.mp hj).2)
    rwa [hS] at h
  · have hlam0 : p.lam ≤ 0 := le_of_not_ge hlam
    have hz (i l : Fin n) : stressYVec p a H τ i l = 0 := by
      by_cases h : i=l
      · subst l; simp [stressYVec]
      · simp [stressYVec,h,Real.sqrt_eq_zero_of_nonpos (fast_scaledStress_nonpos p a hlam0 H τ i l)]
    simp only [hz,crossNorm, norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,inner_zero_right,sub_zero,Real.sqrt_zero,Finset.sum_const_zero]
    positivity

end RepulsiveChaos
