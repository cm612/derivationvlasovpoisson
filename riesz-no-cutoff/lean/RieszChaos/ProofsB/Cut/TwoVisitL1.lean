module

public import RieszChaos.ProofsB.Cut.TwoVisitEstimate

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Bound the first norm of the signed, time-integrated sum by the unsigned
quantity controlled in `cut_twoVisit_estimate`. -/
theorem cut_twoVisit_l1 (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    (f : ℝ → Phase → ℝ) (s : ℝ) [SFinite (productLaw f s N)]
    (E : Fin N → Fin N → (ℝ × Config N) → ℝ)
    (hm : ∀ i j, Measurable (E i j)) :
    let m := signm row N
    let h := signH row N
    let μ := productLaw f s N
    let a := ((N : ℝ) * m)⁻¹
    (∫⁻ Z, ENNReal.ofReal |a * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in Ioc (20 * m) h, E i j (u,Z)| ∂μ) ≤
      ENNReal.ofReal a *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          ∫⁻ p, ENNReal.ofReal |E i j p| ∂cut_twoVisitLaw f s row N := by
  dsimp only
  let μ := productLaw f s N
  let νt := volume.restrict (Ioc (20 * signm row N) (signH row N))
  let a := ((N : ℝ) * signm row N)⁻¹
  have hm0 : 0 < signm row N := lengthScale_pos row.m hN
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let F (i j : Fin N) (Z : Config N) := ∫⁻ u, ENNReal.ofReal |E i j (u,Z)| ∂νt
  have hFm (i j : Fin N) : Measurable (F i j) :=
    ((continuous_abs.measurable.comp (hm i j)).ennreal_ofReal).lintegral_prod_left'
  have hp (i j : Fin N) (Z : Config N) :
      ENNReal.ofReal |∫ u, E i j (u,Z) ∂νt| ≤ F i j Z := by
    have h := eNorm_integral_le_lintegral_eNorm (μ := νt) (fun u => E i j (u,Z))
    simpa only [Real.eNorm_eq_ofReal_abs] using h
  calc
    _ ≤ ∫⁻ Z, ENNReal.ofReal a *
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), F i j Z) ∂μ := by
      apply lintegral_mono
      intro Z
      change ENNReal.ofReal |a * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          ∫ u, E i j (u,Z) ∂νt| ≤ _
      rw [abs_mul, abs_of_nonneg ha, ENNReal.ofReal_mul ha]
      apply mul_le_mul_right
      refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
      refine Finset.sum_le_sum fun i _ => ?_
      refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _)]
      exact Finset.sum_le_sum fun j _ => hp i j Z
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum _ (fun i _ => Finset.measurable_fun_sum _ (fun j _ => hFm i j))]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lintegral_finsetSum _ (fun j _ => hFm i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (lintegral_prod_symm' (μ := νt) (ν := μ) _
        ((continuous_abs.measurable.comp (hm i j)).ennreal_ofReal)).symm

end RieszChaos.ProofsB
