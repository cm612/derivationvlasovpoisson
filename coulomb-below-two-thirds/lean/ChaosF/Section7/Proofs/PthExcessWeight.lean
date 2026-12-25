module

public import ChaosF.Section7.RestartDefs

/-! # Time weight at a direct marker encounter (L8185–8234) -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory

theorem pth_excess_weight {N : ℕ} (a b t H : ℝ) (hab : a ≤ b)
    (ht : ∀ u ∈ Icc a b, |t-u| ≤ 4*H)
    (V : Finset (Fin N)) (k : Fin N) (hk : k ∈ V) (f : Fin N → ℝ → Pos)
    (hf : ∀ j ∈ V, ContinuousOn (f j) (Icc a b)) :
    ‖∫ u in a..b, (t-u) • ∑ j ∈ V, charge N • f j u‖ ≤
      4*H * (∑ j ∈ V.erase k, ∫ u in a..b, charge N * ‖f j u‖) +
      ∫ u in a..b, |t-u| * (charge N * ‖f k u‖) := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hc : ContinuousOn (fun u => t-u) (Icc a b) := continuousOn_const.sub continuousOn_id
  have hw j (hj : j ∈ V) : ContinuousOn (fun u => (t-u) • charge N • f j u) (Icc a b) :=
    hc.smul ((show ContinuousOn (fun _ : ℝ => charge N) (Icc a b) from continuousOn_const).smul (hf j hj))
  have he : (fun u => (t-u) • ∑ j ∈ V, charge N • f j u) =
      fun u => ∑ j ∈ V, (t-u) • charge N • f j u := by
    funext u
    rw [Finset.smul_sum]
  rw [he,intervalIntegral.integral_finsetSum (fun j hj => (hw j hj).intervalIntegrable_of_Icc hab)]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_erase_add _ _ hk, Finset.mul_sum]
  apply add_le_add
  · refine Finset.sum_le_sum fun j hj => ?_
    have hfj := hf j (Finset.mem_of_mem_erase hj)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun u hu => ?_)
      ((continuousOn_const.mul (continuousOn_const.mul hfj.norm)).intervalIntegrable_of_Icc hab)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_right (ht u (Ioc_subset_Icc_self hu)) (by positivity)
  · refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun u _ => ?_)
      ((hc.abs.mul (continuousOn_const.mul (hf k hk).norm)).intervalIntegrable_of_Icc hab)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg hq]

end ChaosF.Proofs
