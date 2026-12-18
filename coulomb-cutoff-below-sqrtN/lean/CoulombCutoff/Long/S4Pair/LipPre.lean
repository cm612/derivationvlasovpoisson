module

public import CoulombCutoff.Long.S4Pair.ShortAverage
public import CoulombCutoff.Long.S4Pair.MeasPre
public import CoulombCutoff.Long.S2Law.RefDensityScore
public import CoulombCutoff.Short.S4Average.Pairs

/-!
# Upstream lemmas for the local-Lipschitz calculus (auxiliary to node B.4.15)

Auxiliary; realises no numbered statement of rev3.  These declarations were moved here, unchanged,
from `FixedCoreDefs` (`fixedCore_lScale_pos`, `IsCutoffProfile.mem_Icc_fixedCore`), `AssemblyAuxFlow` (`IsCutoffKernel.nonneg_C₀`) and `MeasAux`
(`PairEnv.measAux_Ukernel_rep`), so that the `MeasAuxLip*` modules and `ADiffAux` (upstream of
`AssemblyAux`) can use them.

Main declarations: `fixedCore_lScale_pos`, `IsCutoffKernel.nonneg_C₀`, `IsCutoffProfile.mem_Icc_fixedCore`,
`PairEnv.measAux_Ukernel_rep`, `measAux_mLong_mem`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-- `0 ≤ m < 1` for `N ≥ 2`, `β ≥ 1/2`, `κ > 0` (`m = L^{-e}`, `L = N^{1/42} > 1`,
`e ≥ (21 + 3y)/2 > 0`). -/
theorem measAux_mLong_mem {β κ : ℝ} (hβ : 1 / 2 ≤ β) (hκ : 0 < κ) {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ mLong β κ N ∧ mLong β κ N < 1 := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 1 < lScale N := Real.one_lt_rpow hN1 (by norm_num)
  have he : 0 < eExp β κ := by
    unfold eExp eZero yExp
    have h1 : (21 + 3 * (42 * β - 21)) / 2 ≤
        max (21 - 3 * aStar β / 2) ((21 + 3 * (42 * β - 21)) / 2) := le_max_right _ _
    linarith
  exact ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_lt_one_of_one_lt_of_neg hL (by linarith)⟩

end CoulombCutoff
