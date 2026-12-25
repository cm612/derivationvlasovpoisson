module

public import RieszChaos.ProofsB.Dense.LocalGridConstruction

/-! # The sparse mesh keeps both observational Fisher errors bounded -/

@[expose] public section
namespace RieszChaos.ProofsB

/-- The original observation population controls even a crude
entrywise-to-HS estimate: the m⁶ projection and m²⁴ mixture costs
remain bounded before comparing with the divergent logarithm. -/
theorem dense_sparse_fisher_error_budget {A R : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D)
    (j : ℕ) :
    (1-posteriorP (G.s j) (k (G.s j)))*(G.m j:ℝ)^6 ≤ 1 ∧
      (G.m j:ℝ)^24/(G.s j:ℝ) ≤ 1 := by
  let N := G.s j
  let m := G.m j
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N from (by decide : 0<2).trans_le (G.population j).1)
  have hN₁ : (1:ℝ) ≤ N := by
    exact_mod_cast (show 1 ≤ N from (by decide : 1≤2).trans (G.population j).1)
  have hm : (0:ℝ) < m := by exact_mod_cast (show 0 < m from (by decide : 0<2).trans_le (G.hm j))
  let d := max (1:ℝ) ((N:ℝ)-k N)
  have hd : 0 < d := zero_lt_one.trans_le (le_max_left _ _)
  have hfrac : 1-posteriorP N (k N) ≤ Real.exp (-denseRN k N) := by
    unfold denseRN posteriorP
    rw [Real.exp_neg,Real.exp_log (div_pos hN hd),inv_div]
    change 1-(k N:ℝ)/N ≤ d/N
    rw [← div_self hN.ne',← sub_div]
    exact div_le_div_of_nonneg_right (le_max_right _ _) hN.le
  have hm' : (m:ℝ)^6 ≤ Real.exp (denseRN k N) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hm]
    have h := (G.mesh j).2.2.1
    change Real.log (m:ℝ) ≤ denseRN k N/6 at h
    exact Real.exp_le_exp.mpr (by norm_num; linarith)
  constructor
  · refine (mul_le_mul hfrac hm' (pow_nonneg hm.le _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  · apply (div_le_one hN).mpr
    have h := (G.mesh j).1
    change (m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) at h
    calc
      _ ≤ ((N:ℝ)^((1:ℝ)/10000))^24 := pow_le_pow_left₀ hm.le h _
      _ = (N:ℝ)^((1:ℝ)/10000*24) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]; norm_num
      _ ≤ (N:ℝ)^((1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
      _ = _ := Real.rpow_one _

end RieszChaos.ProofsB
