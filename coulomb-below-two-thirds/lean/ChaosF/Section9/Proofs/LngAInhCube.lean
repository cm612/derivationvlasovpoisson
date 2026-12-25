module

public import ChaosF.Section9.Proofs.LngAClosed

/-! # Comparing the cubic and quadratic inherited impulse weights -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open S9 Set MeasureTheory

theorem lngA_inh_cube {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (A : Finset (Fin N)) (i : Fin N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.tf) :
    (∫ u in a..b, ∑ j ∈ A, ((1 + D.r u i j / D.ε) ^ 3)⁻¹) ≤
      ∫ u in a..b, ∑ j ∈ A, ((1 + D.r u i j / D.ε) ^ 2)⁻¹ := by
  have hε := block_eps_pos D hN
  have hbase (u : ℝ) (j : Fin N) : 1 ≤ 1 + D.r u i j / D.ε := by
    unfold Block.r
    exact le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hε.le)
  have hcont (p : ℕ) (j : Fin N) :
      ContinuousOn (fun u => ((1 + D.r u i j / D.ε) ^ p)⁻¹) (Icc a b) := by
    have hd := ((lngA_phys_gamma D hD i).sub (lngA_phys_gamma D hD j)).mono (Icc_subset_Icc ha hb)
    refine ((continuousOn_const.add (hd.norm.div_const D.ε)).pow p).inv₀ (fun u _ => ?_)
    exact (pow_pos (zero_lt_one.trans_le (hbase u j)) _).ne'
  have hint (p : ℕ) : IntervalIntegrable (fun u => ∑ j ∈ A, ((1 + D.r u i j / D.ε) ^ p)⁻¹)
      volume a b :=
    (continuousOn_finsetSum A fun j _ => hcont p j).intervalIntegrable_of_Icc hab
  refine intervalIntegral.integral_mono_on hab (hint 3) (hint 2) fun u _ => ?_
  exact Finset.sum_le_sum fun j _ =>
    inv_anti₀ (pow_pos (zero_lt_one.trans_le (hbase u j)) 2)
      (pow_le_pow_right₀ (hbase u j) (by decide : 2 ≤ 3))

end ChaosF.Proofs
