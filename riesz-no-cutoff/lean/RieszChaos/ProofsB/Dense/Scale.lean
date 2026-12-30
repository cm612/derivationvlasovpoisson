module

public import RieszChaos.ProofsB.InfoGram.BlockScale
public import RieszChaos.Information.ShortDenseDefs

/-! # Dense active scales and the marginal-projection cost -/

@[expose] public section
namespace RieszChaos
open Set Filter

theorem denseRN_bounds {k : ℕ → ℕ} {N : ℕ} (hN : 1≤N) (hk : k N≤N) :
    0≤denseRN k N ∧ denseRN k N≤Real.log N := by
  let d := max (1:ℝ) ((N:ℝ)-k N)
  have hn₁ : (1:ℝ)≤N := by exact_mod_cast hN
  have hn : (0:ℝ)<N := zero_lt_one.trans_le hn₁
  have h₁ : 1≤d := le_max_left _ _
  have hd : 0<d := zero_lt_one.trans_le h₁
  have hnD : d≤(N:ℝ) := max_le hn₁ (sub_le_self _ (Nat.cast_nonneg _))
  constructor
  · exact Real.log_nonneg ((le_div_iff₀ hd).2 (by simpa only [one_mul] using hnD))
  · exact Real.log_le_log (div_pos hn hd) (div_le_self hn.le h₁)

/-- The cost of replacing the full information matrix by its observed
fraction is exponentially small in the defect scale whenever the grid
is within the permitted polynomial window. -/
theorem dense_marginal_grid_cost {k : ℕ → ℕ} {N m : ℕ} (hN : 1≤N) (hk : k N≤N)
    (hm : 2≤m) (hmesh : Real.log (m:ℝ)≤denseRN k N/6) :
    (1-(k N:ℝ)/N)*(m:ℝ)^3 ≤ Real.exp (-(denseRN k N/2)) := by
  let d := max (1:ℝ) ((N:ℝ)-k N)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hmp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have hd : 0<d := zero_lt_one.trans_le (le_max_left _ _)
  have hfrac : 1-(k N:ℝ)/N ≤ Real.exp (-denseRN k N) := by
    unfold denseRN
    rw [Real.exp_neg,Real.exp_log (div_pos hn hd),inv_div]
    change 1-(k N:ℝ)/N≤d/N
    rw [← div_self hn.ne',← sub_div]
    exact div_le_div_of_nonneg_right (le_max_right _ _) hn.le
  have hm' : (m:ℝ)^3 ≤ Real.exp (denseRN k N/2) := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hmp]
    exact Real.exp_le_exp.mpr (by linarith only [hmesh])
  have h := mul_le_mul hfrac hm' (pow_nonneg hmp.le _) (Real.exp_pos _).le
  refine h.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end RieszChaos
