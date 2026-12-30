module

public import RieszChaos.ProofsB.Cut.TreeMomentScales
public import RieszChaos.ProofsB.Cut.RowBlock

@[expose] public section
namespace RieszChaos.ProofsB

theorem cut_row_budget {r : ScalesRow} (hr : IsSignScaleRow r)
    {N : ℕ} (hN : 1 ≤ N) (tr : Bool) :
    let K := (N:ℝ) * (if tr then (N:ℝ) else 1)
    let P := signRstar r N ^ (2+(r.d:ℝ)) * (if tr then signM r N else 1)
    (K * P)^64 ≤ (N:ℝ)^(-192/100:ℝ) := by
  intro K P
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  have hM := (cut_tree_moment_scales r hr hN).2.2.2.2
  have hx : 0 < signRstar r N := signRstar_pos r hN
  have hq : (N:ℝ) * signRstar r N ^ (2+(r.d:ℝ)) ≤ (N:ℝ)^(-3/100:ℝ) := by
    unfold signRstar lengthScale
    rw [← Real.rpow_mul hp.le]
    have hm (x : ℝ) : (N:ℝ) * (N:ℝ)^x = (N:ℝ)^(1+x) := by
      rw [Real.rpow_add hp,Real.rpow_one]
    rw [hm]
    apply Real.rpow_le_rpow_of_exponent_le hn
    rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical,scalesRowCoulomb]
  have hkp : K * P ≤ (N:ℝ)^(-3/100:ℝ) := by
    cases tr
    · simpa [K,P] using hq
    · simp only [K,P,ite_true]
      rw [mul_mul_mul_comm]
      exact (mul_le_of_le_one_right (by positivity) hM).trans hq
  have hm : 0 ≤ signM r N := by
    have := signm_pos r hN
    unfold signM
    positivity
  refine (pow_le_pow_left₀ (by cases tr <;> simp [K,P] <;> positivity) hkp 64).trans_eq ?_
  rw [← Real.rpow_mul_natCast hp.le]
  norm_num

theorem cut_row_count (D : CutTrial) {N : ℕ} (a : Fin 64 → CutTreeBlock N) (tr : Bool)
    (ht : ∀ i, (a i).k.isSome = tr) :
    signM D.row N ^ signTripleCount (fun e => cut_row_block D (a e)) =
      (if tr then signM D.row N else 1)^64 := by
  cases tr <;> simp [signTripleCount,fun i => (cut_row_indices D (a i)).2,ht]

end RieszChaos.ProofsB
