module
public import RepulsiveChaos.Fast.Passage.Count

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

set_option maxHeartbeats 500000 in
/-- P7.9 summed over the selected good excursions. The kinetic contribution
can be charged to all fast excursions, and the metric offset by the retained count. -/
theorem good_levelBudget_of_affine {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (hσ : p.sigma ≤ 1/2) (P : CoordinateProj d) (H s rho c K C : ℝ) (hK : 1 ≤ K) (hC : 0 < C)
    (hgeom : FastGeometryAt c K) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (tests : FrameTests d) (htests : tests.Valid)
    (hAffine : ∀ (i j : Fin n) (e : ℝ × ℝ), i ≠ j → retainedExcursion a H s rho i j e →
      fastPassage p a H c i j e → fastExteriorGood a H c i j e →
      excursionAffine a P H tests i j e ≤ C*(impactParameter a H i j e+excursionDirection a H i j e+metricKappa p+
        (e.2-e.1)*(∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests i+kineticRow p a P H τ tests j))) :
    levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e) ≤
      ENNReal.ofReal (C+1)*
      (ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e : ℝ × ℝ,
        if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e then
          ENNReal.ofReal (impactParameter a H i j e+excursionDirection a H i j e) else 0) +
        ENNReal.ofReal (4*ell p H*(p.k:ℝ)^2) +
        ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e : ℝ × ℝ,
          if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e then
            ENNReal.ofReal ((e.2-e.1)*(∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests i+kineticRow p a P H τ tests j))
          else 0)) := by
  classical
  let sel (i j : Fin n) (e : ℝ × ℝ) := retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e
  let F (i j : Fin n) (e : ℝ × ℝ) : ℝ≥0∞ := if sel i j e then ENNReal.ofReal (excursionDirection a H i j e+excursionAffine a P H tests i j e) else 0
  let X (i j : Fin n) (e : ℝ × ℝ) : ℝ≥0∞ := if sel i j e then ENNReal.ofReal (impactParameter a H i j e+excursionDirection a H i j e) else 0
  let Y (i j : Fin n) (e : ℝ × ℝ) : ℝ≥0∞ := if sel i j e then ENNReal.ofReal (metricKappa p) else 0
  let Z (i j : Fin n) (e : ℝ × ℝ) : ℝ≥0∞ := if retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e then
    ENNReal.ofReal ((e.2-e.1)*(∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests i+kineticRow p a P H τ tests j)) else 0
  have hterm (i j : Fin n) (e : ℝ × ℝ) : F i j e ≤ ENNReal.ofReal (C+1)*(X i j e+Y i j e+Z i j e) := by
    by_cases he : sel i j e
    · have h := hAffine i j e (retained_ne he.1) he.1 he.2.1 he.2.2
      obtain ⟨τ,ht,hrt,_⟩ := impact_geometry_checked a H (StressChord.speedScale_pos hH) s rho K hK hrho p ha hs i j e
        (retained_ne he.1) he.1 (fun τ hτ => (hgeom p a ha hσ H s rho hH hs hrho i j e (retained_ne he.1) he.1 he.2.1 he.2.2 τ hτ).1)
      have hB : 0 ≤ impactParameter a H i j e := (norm_nonneg _).trans hrt
      have hκ : 0 ≤ metricKappa p := by unfold metricKappa; positivity
      have hkin : 0 ≤ (e.2-e.1)*(∫ τ in Icc e.1 e.2,kineticRow p a P H τ tests i+kineticRow p a P H τ tests j) :=
        mul_nonneg (sub_nonneg.mpr he.1.1.2.1.le) (integral_nonneg fun τ => add_nonneg
          (kineticRow_nn p a P H τ tests (fun b hb => (htests b hb).1) i) (kineticRow_nn p a P H τ tests (fun b hb => (htests b hb).1) j))
      have hgood : retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e := ⟨he.1,he.2.1⟩
      have hBD : 0 ≤ impactParameter a H i j e+excursionDirection a H i j e := add_nonneg hB (crossNorm_nonneg _ _)
      simp only [F,X,Y,Z,if_pos he,if_pos hgood]
      rw [← ENNReal.ofReal_add hBD hκ,
        ← ENNReal.ofReal_add (by positivity) hkin,← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith
    · simp [F,he]
  have hF : levelBudget p a P H s rho tests (fun i j e => fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e) =
      ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,F i j e) := by
    unfold levelBudget
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply tsum_congr
    intro e
    by_cases he : retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e <;> simp [F,sel,he]
  rw [hF]
  change ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,F i j e) ≤
      ENNReal.ofReal (C+1)*(ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,X i j e)+
      ENNReal.ofReal (4*ell p H*(p.k:ℝ)^2)+ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,Z i j e))
  calc
    _ ≤ ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,ENNReal.ofReal (C+1)*(X i j e+Y i j e+Z i j e)) := by
      apply mul_le_mul_right
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ENNReal.tsum_le_tsum (hterm i j)
    _ = ENNReal.ofReal (C+1)*(ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,X i j e)+
      ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,Y i j e)+
      ENNReal.ofReal (ell p H)*(∑ i,∑ j ∈ Finset.Ioi i,∑' e,Z i j e)) := by
      simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_add,← Finset.mul_sum,Finset.sum_add_distrib]
      simp only [mul_add]
      ac_rfl
    _ ≤ _ := by
      apply mul_le_mul_right
      apply add_le_add_left
      apply add_le_add_right
      refine le_trans ?_ (kappa_count_bound p a ha H s rho hH hs hrho (fun i j e => fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e))
      apply mul_le_mul_right
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply ENNReal.tsum_le_tsum
      intro e
      by_cases he : sel i j e <;> simp [Y,sel,he]

end RepulsiveChaos
