module
public import RieszChaos.ProofsB.Mid.MidTripleLIntegralNormalized
@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
/-- A finite distinct-triple sum of bounded measurable kernels is
bounded and square integrable; no quantitative estimate is claimed. -/
theorem mid_triple_bounded {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {N : ℕ} (V : Fin N→Fin N→Fin N→X→ℝ) (hVm : ∀ i j k,Measurable (V i j k))
    {B : ℝ} (hB : 0≤B) (hVb : ∀ i j k x, |V i j k x|≤B) (a : ℝ) :
    let H (x : X) := a*midTripleSum (fun i j k=>V i j k x)
    Measurable H ∧ (∀ x,|H x|≤|a| *(N:ℝ)^3*B) ∧
    Integrable H μ ∧ Integrable (fun x=>H x^2) μ := by
  intro H
  have hHm : Measurable H := by
    unfold H midTripleSum
    exact measurable_const.mul (Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>Finset.measurable_sum _ (fun k _=>by split_ifs; exact hVm i j k; exact measurable_const))))
  have hHb (x : X) : |H x|≤|a| *(N:ℝ)^3*B := by
    unfold H midTripleSum
    rw [abs_mul]
    have hlocal (i j k : Fin N) : |(if i≠j ∧ i≠k ∧ j≠k then V i j k x else 0)|≤B := by split_ifs; exact hVb i j k x; simpa using hB
    have hS := Finset.abs_sum_le_sum_abs (fun i : Fin N=>∑ j,∑ k,if i≠j ∧ i≠k ∧ j≠k then V i j k x else 0) Finset.univ
    have hS' : |∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,if i≠j ∧ i≠k ∧ j≠k then V i j k x else 0|≤(N:ℝ)^3*B := by
      refine hS.trans ((Finset.sum_le_sum (fun i _=>(Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun j _=>(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _=>hlocal i j k)))))).trans_eq ?_)
      simp [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hS' (abs_nonneg _)).trans_eq (by ring)
  have hI : Integrable H μ := (integrable_const _).mono' hHm.aestronglyMeasurable (ae_of_all _ fun x=>by rw [Real.norm_eq_abs]; exact hHb x)
  have hI2 : Integrable (fun x=>H x^2) μ := (integrable_const ((|a| *(N:ℝ)^3*B)^2)).mono' (hHm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hHb x) 2)
  exact ⟨hHm,hHb,hI,hI2⟩
end RieszChaos.ProofsB
