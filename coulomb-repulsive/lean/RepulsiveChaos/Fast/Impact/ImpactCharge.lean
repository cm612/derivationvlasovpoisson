module
public import RepulsiveChaos.Fast.Impact.RotationBudget
public import RepulsiveChaos.Fast.Impact.CrossBudget

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

set_option maxHeartbeats 400000 in
/-- Split the total impact/direction expense into the cross and rotation sums,
using the same fast constant and genuine interval integrals. -/
theorem impact_charge_split {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (hσ : p.sigma ≤ 1/2) (H s rho c K : ℝ) (hK : 1 ≤ K) (hgeom : FastGeometryAt c K)
    (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1) :
    ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e : ℝ × ℝ,
      if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e then
        ENNReal.ofReal (impactParameter a H i j e+excursionDirection a H i j e) else 0) ≤
    ENNReal.ofReal (12*K)*(ENNReal.ofReal (ProfileFamily.Cg*(budgetT p a s+budgetW p a s)/H^2) +
      ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e then
          ENNReal.ofReal (∫ τ in Icc e.1 e.2, ‖deriv (fun u => fastDirection a H u i j) τ‖) else 0)) := by
  classical
  have hHp := StressChord.speedScale_pos hH
  let sel (i j : Fin n) (e : ℝ × ℝ) := retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e
  let P (i j : Fin n) (e : ℝ × ℝ) : ℝ≥0∞ := if sel i j e then
    ENNReal.ofReal (impactParameter a H i j e+excursionDirection a H i j e) else 0
  let Q (i j : Fin n) (e : ℝ × ℝ) : ℝ≥0∞ := if sel i j e then
    ENNReal.ofReal (∫ τ in Icc e.1 e.2,crossNorm (relX a (τ/H) i j) (scaledW a H τ i j)) else 0
  let R (i j : Fin n) (e : ℝ × ℝ) : ℝ≥0∞ := if sel i j e then
    ENNReal.ofReal (∫ τ in Icc e.1 e.2,‖deriv (fun u => fastDirection a H u i j) τ‖) else 0
  have hterm (i j : Fin n) (e : ℝ × ℝ) : P i j e ≤ ENNReal.ofReal (12*K)*(Q i j e+R i j e) := by
    by_cases he : sel i j e
    · simp only [P,Q,R,he,if_true]
      have hv (τ : ℝ) (hτ : τ ∈ Icc e.1 e.2) :=
        (hgeom p a ha hσ H s rho hH hs hrho i j e (retained_ne he.1) he.1 he.2.1 he.2.2 τ hτ).1
      have hI := (fastDirection_regular p a ha H s rho K hHp hs hrho hK i j (retained_ne he.1) e he.1 hv).2.2.1
      have hX := crossNorm_relX_integrable p a ha H s hHp hs i j he.1.1.1 he.1.1.2.2.1
      have h := impact_excursion_bound_at p a ha hσ H s rho c K hK hgeom hH hs hrho i j e (retained_ne he.1) he.1 he.2.1 he.2.2
      rw [integral_add hX hI] at h
      exact (ENNReal.ofReal_le_ofReal h).trans (by rw [ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul_right ENNReal.ofReal_add_le _)
    · simp [P,Q,R,he]
  have hcross : ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,Q i j e) ≤
      ENNReal.ofReal (ProfileFamily.Cg*(budgetT p a s+budgetW p a s)/H^2) := by
    refine le_trans ?_ (impact_cross_budget p a ha hσ H s rho c hH hs hrho)
    apply mul_le_mul_right
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    apply ENNReal.tsum_le_tsum
    intro e
    by_cases he : sel i j e
    · have hv (τ : ℝ) (hτ : τ ∈ Icc e.1 e.2) :=
        (hgeom p a ha hσ H s rho hH hs hrho i j e (retained_ne he.1) he.1 he.2.1 he.2.2 τ hτ).2
      simp only [Q,if_pos he]
      rw [if_pos ⟨he.1,he.2.1,he.2.2,hv⟩]
    · simp [Q,he]
  change ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,P i j e) ≤
    ENNReal.ofReal (12*K)*(ENNReal.ofReal (ProfileFamily.Cg*(budgetT p a s+budgetW p a s)/H^2)+
      ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,R i j e))
  calc
    _ ≤ ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,ENNReal.ofReal (12*K)*(Q i j e+R i j e)) := by
      apply mul_le_mul_right
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ENNReal.tsum_le_tsum (hterm i j)
    _ = ENNReal.ofReal (12*K)*(ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,Q i j e) +
        ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,R i j e)) := by
      simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,← Finset.mul_sum,Finset.sum_add_distrib]
      simp only [mul_add]
      ac_rfl
    _ ≤ _ := mul_le_mul_right (add_le_add_left hcross _) _

end RepulsiveChaos
