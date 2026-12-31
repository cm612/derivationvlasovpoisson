module

public import CoulombCutoff.Short.S5Consequences.FluctuationsPath
public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Long.S7Fluct.Adjoint
public import CoulombCutoff.Long.S6Visits.Sharpness

/-!
# Remark 7, path space: convergence in `C([0,T], H^{-r}(ℝ⁶))` (`fluctuationPathLimit_holds`)

Proof of `FluctuationPathLimit` from Theorem 4 of rev3 (`fluct_holds`, its convergence in law
`FluctLimitStatement`), specialised to the short datum: the reference density is `W = fin`
(`IsShortDatum.isLongDatum`), the kernels are `maxCutoffKernel ω (shortCutoff N)` with the
constant `C₀ = 4` (`sharp_maxCutoffKernel_four`), `β = 51/100` (`cutoffScale (51/100) N = shortCutoff N`
definitionally), the branch `β ≤ 67/120` of the hypotheses, and the adjoint family `b` of
`exists_adjointFamily`. The path space `C([0,T], HNeg r)`, the instance `MeasurableSpace` and
`fluctPath` are the ones of `FluctuationsPath.lean`, which the long statement uses as well.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter Topology

/-- **Remark 7, last sentence** (rev4 L829-831; R4.5.3): the path convergence, proved from
Theorem 4 of rev3 (`fluct_holds`). -/
theorem fluctuationPathLimit_holds : FluctuationPathLimit := by
  intro ω hω T hT c hc M B r hr fin hfin f hf hf0 Φ hΦ
  obtain ⟨n, hD⟩ := hfin.isLongDatum
  obtain ⟨b, hb⟩ := exists_adjointFamily ω hω T hT fin n fin hD f hf hf0
  have hβ : (51 / 100 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) (14 / 25) := ⟨by norm_num, by norm_num⟩
  obtain ⟨μ, hμ1, hμ2, hμ3, -, hlim⟩ := fluct_holds.2.2 ω hω T hT (51 / 100) hβ c hc 4 r hr
    fin n fin hD f hf hf0 (Or.inl (by norm_num)) b hb
  refine ⟨μ, hμ1, hμ2, hμ3, fun g => ?_⟩
  have hK : ∀ N : ℕ, 2 ≤ N → IsCutoffKernel ω (cutoffScale (51 / 100) N) 4
      (maxCutoffKernel ω (shortCutoff N)) := fun N hN => by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact sharp_maxCutoffKernel_four ω (shortCutoff N) hω
      (Real.rpow_pos_of_pos (by linarith) _)
  exact hlim (fun N => maxCutoffKernel ω (shortCutoff N)) hK Φ hΦ g

end CoulombCutoff
