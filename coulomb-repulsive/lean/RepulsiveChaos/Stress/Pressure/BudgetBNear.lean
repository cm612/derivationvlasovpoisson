module
public import RepulsiveChaos.Stress.Pressure.BudgetBRestricted

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

theorem pressure_radius_le_one_of_shell (q : Bool × ℕ) (r : ℝ)
    (hr : r ≤ 1) (hq : pressureTransverseRadius q/2 < r) :
    pressureTransverseRadius q ≤ 1 := by
  rcases q with ⟨b,j⟩
  cases b
  · simp [pressureTransverseRadius]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  · simp [pressureTransverseRadius,pow_succ] at hq
    have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    linarith

theorem pressure_near_cross_pointwise {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (m : ℕ) (hm : (p.N:ℝ)^p.D ≤ (2:ℝ)^m)
    (t : ℝ) (ht : t ∈ Icc 0 p.T) (i : Fin n) :
    pressureNearMuRow a t i*pressureCoveredForceRow p a (((2:ℝ)^m)⁻¹) t i ≤
      ∑ q ∈ (Finset.univ : Finset Bool).product (Finset.range m),
        8*ProfileFamily.Cg^2*dimForce p (pressureTransverseRadius q)*
          (pressureShellRow a (pressureTransverseRadius q) t i*pressureCountRow a (pressureTransverseRadius q) t i) := by
  let J := Finset.univ.filter (fun j : Fin n => i ≠ j)
  let L := (Finset.univ : Finset Bool).product (Finset.range m)
  let M (j : Fin n) := if relR a t i j ≤ 1 ∧ ‖relV a t i j‖ ≤ 1 then stressMu (relR a t i j) else 0
  let F (l : Fin n) := if ((2:ℝ)^m)⁻¹ < relR a t i l ∧ ‖relV a t i l‖ ≤ 1 then pressureClampedForce p (relR a t i l) else 0
  let S (q : Bool × ℕ) (j : Fin n) := pressureShellKernel (pressureTransverseRadius q) (relR a t i j) ‖relV a t i j‖
  let C (q : Bool × ℕ) (j : Fin n) := pressureCountKernel (pressureTransverseRadius q) (relR a t i j) ‖relV a t i j‖
  have hs (q : Bool × ℕ) (j : Fin n) : 0 ≤ S q j := by unfold S pressureShellKernel; split <;> norm_num
  have hc (q : Bool × ℕ) (j : Fin n) : 0 ≤ C q j := by unfold C pressureCountKernel; split <;> norm_num
  have hnon (q : Bool × ℕ) (j l : Fin n) :
      0 ≤ 4*ProfileFamily.Cg^2*dimForce p (pressureTransverseRadius q)*(S q j*C q l + C q j*S q l) := by
    have hF := pressure_dimForce_nonneg p ha.valid _ (pressure_transverseRadius_pos q).le
    exact mul_nonneg (mul_nonneg (by positivity) hF) (add_nonneg (mul_nonneg (hs q j) (hc q l)) (mul_nonneg (hc q j) (hs q l)))
  have hbound (j l : Fin n) (hj : j ∈ J) (hl : l ∈ J) :
      M j*F l ≤ ∑ q ∈ L, 4*ProfileFamily.Cg^2*dimForce p (pressureTransverseRadius q)*(S q j*C q l + C q j*S q l) := by
    unfold M F
    by_cases hj' : relR a t i j ≤ 1 ∧ ‖relV a t i j‖ ≤ 1
    · rw [if_pos hj']
      by_cases hl' : ((2:ℝ)^m)⁻¹ < relR a t i l ∧ ‖relV a t i l‖ ≤ 1
      · rw [if_pos hl',pressureClampedForce,max_eq_right (show 0 ≤ relR a t i l from norm_nonneg _)]
        have hF := pressure_dimForce_nonneg p ha.valid (relR a t i l) (norm_nonneg _)
        have hμ := (stressMu_pos_le_one (relR a t i j)).2
        have hμF : stressMu (relR a t i j)*dimForce p (relR a t i l) ≤ dimForce p (relR a t i l) := by
          simpa using mul_le_mul_of_nonneg_right hμ hF
        by_cases hrl : relR a t i j ≤ relR a t i l
        · obtain ⟨q,hq,hq₁,hq₂⟩ := pressure_radius_covered m _ hl'.1 ((pressure_radius_polyCap p a ha t ht i l).trans hm)
          refine hμF.trans (le_trans ?_ (Finset.single_le_sum (fun q _ => hnon q j l) hq))
          have hFq := pressure_force_shell_upper p ha.valid _ _ (pressure_transverseRadius_pos q) hq₁ hq₂
          have hS : S q l = 1 := by unfold S pressureShellKernel; rw [if_pos ⟨hq₁,hq₂,hl'.2⟩]
          have hC : C q j = 1 := by unfold C pressureCountKernel; rw [if_pos ⟨hrl.trans hq₂,hj'.2⟩]
          rw [hS,hC,one_mul]
          have hq0 := pressure_dimForce_nonneg p ha.valid _ (pressure_transverseRadius_pos q).le
          refine hFq.trans ?_
          apply le_mul_of_one_le_right (by positivity)
          linarith [mul_nonneg (hs q j) (hc q l)]
        · have hrl' := le_of_not_ge hrl
          obtain ⟨q,hq,hq₁,hq₂⟩ := pressure_radius_covered m _ (hl'.1.trans_le hrl')
            ((pressure_radius_polyCap p a ha t ht i j).trans hm)
          refine hμF.trans (le_trans ?_ (Finset.single_le_sum (fun q _ => hnon q j l) hq))
          have hq' := pressure_radius_le_one_of_shell q _ hj'.1 hq₁
          have hFl := pressure_dimForce_core_mono p ha.valid _ _
            ((by positivity : 0 < ((2:ℝ)^m)⁻¹).trans hl'.1) (hrl'.trans hq₂) hq'
          have hS : S q j = 1 := by unfold S pressureShellKernel; rw [if_pos ⟨hq₁,hq₂,hj'.2⟩]
          have hC : C q l = 1 := by unfold C pressureCountKernel; rw [if_pos ⟨hrl'.trans hq₂,hl'.2⟩]
          rw [hS,hC,one_mul]
          have hq0 := pressure_dimForce_nonneg p ha.valid _ (pressure_transverseRadius_pos q).le
          refine hFl.trans ?_
          calc
            _ ≤ 4*ProfileFamily.Cg^2*dimForce p (pressureTransverseRadius q) := by linarith
            _ ≤ _ := by
              apply le_mul_of_one_le_right (by positivity)
              linarith [mul_nonneg (hc q j) (hs q l)]
      · rw [if_neg hl',mul_zero]
        exact Finset.sum_nonneg fun q _ => hnon q j l
    · rw [if_neg hj',zero_mul]
      exact Finset.sum_nonneg fun q _ => hnon q j l
  have hM : pressureNearMuRow a t i = ∑ j ∈ J, M j := by
    unfold pressureNearMuRow pressureRestrictedRow pressureRow
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : relR a t i j ≤ 1 ∧ ‖relV a t i j‖ ≤ 1 <;> simp [M,h]
  have hF : pressureCoveredForceRow p a (((2:ℝ)^m)⁻¹) t i = ∑ l ∈ J, F l := by
    unfold pressureCoveredForceRow pressureRestrictedRow pressureRow
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : ((2:ℝ)^m)⁻¹ < relR a t i l ∧ ‖relV a t i l‖ ≤ 1 <;> simp [F,h]
  rw [hM,hF]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ J, ∑ l ∈ J, ∑ q ∈ L, 4*ProfileFamily.Cg^2*dimForce p (pressureTransverseRadius q)*(S q j*C q l+C q j*S q l) :=
      Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl => hbound j l hj hl
    _ = _ := by
      simp_rw [Finset.sum_comm (s:=J) (t:=L)]
      apply Finset.sum_congr rfl
      intro q _
      simp_rw [mul_add,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
      rw [pressure_shellRow_eq,pressure_countRow_eq]
      change 4*ProfileFamily.Cg^2*dimForce p (pressureTransverseRadius q)*((∑ j ∈ J,S q j)*(∑ l ∈ J,C q l)) +
        4*ProfileFamily.Cg^2*dimForce p (pressureTransverseRadius q)*((∑ j ∈ J,C q j)*(∑ l ∈ J,S q l)) = _
      unfold pressureRow
      ring

theorem pressure_near_cross_bound {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (s : ℝ) (hs : s ∈ Icc 0 p.T) (m : ℕ) (hm : (p.N:ℝ)^p.D ≤ (2:ℝ)^m)
    (K : ℝ) (hK : 0 ≤ K)
    (hMix : ∀ u > 0, dimForce p u*pressureRowCross s (pressureShellRow a u) (pressureCountRow a u) ≤ K) :
    pressureRowCross s (pressureNearMuRow a) (pressureCoveredForceRow p a (((2:ℝ)^m)⁻¹)) ≤ 16*ProfileFamily.Cg^2*(m:ℝ)*K := by
  let L := (Finset.univ : Finset Bool).product (Finset.range m)
  let f (q : Bool × ℕ) (t : ℝ) :=
    8*ProfileFamily.Cg^2*dimForce p (pressureTransverseRadius q)*
      (∑ i, pressureShellRow a (pressureTransverseRadius q) t i*pressureCountRow a (pressureTransverseRadius q) t i)
  have hf (q : Bool × ℕ) : IntegrableOn (f q) (Icc 0 s) :=
    (pressure_row_cross_integrable (pressure_shellRow_admissible p a ha s hs _)
      (pressure_countRow_admissible p a ha s hs _)).const_mul _
  unfold pressureRowCross
  have h := integral_mono_ae (pressure_row_cross_integrable (pressure_nearMuRow_admissible p a ha s hs)
    (pressure_coveredForceRow_admissible p a ha s hs _))
    (integrable_finsetSum L fun q _ => hf q) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=s))] with t ht
      have hh : t ∈ Icc 0 p.T := ⟨ht.1,ht.2.trans hs.2⟩
      unfold f
      simp_rw [Finset.mul_sum,Finset.sum_comm (s:=L)]
      exact Finset.sum_le_sum fun i _ => pressure_near_cross_pointwise p a ha m hm t hh i)
  refine h.trans ?_
  rw [integral_finsetSum _ (fun q _ => hf q)]
  calc
    _ ≤ ∑ q ∈ L, 8*ProfileFamily.Cg^2*K := by
      apply Finset.sum_le_sum
      intro q _
      unfold f
      rw [integral_const_mul]
      have hh := hMix (pressureTransverseRadius q) (pressure_transverseRadius_pos q)
      unfold pressureRowCross at hh
      nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 8*ProfileFamily.Cg^2)]
    _ = _ := by simp [L,Finset.card_product,pow_two]; ring

end RepulsiveChaos
