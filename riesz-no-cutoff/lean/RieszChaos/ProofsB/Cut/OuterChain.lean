module

public import RieszChaos.ProofsB.Cut.OuterJoin

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

/-- Peel full shells from the inner endpoint, leaving at most one fractional annulus. -/
theorem cut_outer_chain (D : CutTrial) {N : ℕ} (hn : 1 ≤ N) {p C K R B : ℝ}
    (hp : 0 < p) (hK : 0 ≤ K)
    (hinc : ∀ a : ℝ, 0 < a → C * (2*a)^p = K * ((2*a)^p - a^p))
    (hfull : ∀ a : ℝ, 0 < a → (N:ℝ)^(-((17:ℝ)/100)) ≤ 2*a → 2*a ≤ R →
      cut_outer_step D N a (2*a) (C*(2*a)^p))
    (hlast : ∀ a : ℝ, a ≤ R → R < 2*a → cut_outer_step D N a R B)
    (k : ℕ) {a : ℝ} (ha : 0 < a) (hs : (N:ℝ)^(-((17:ℝ)/100)) ≤ 2*a)
    (har : a ≤ R) (hk : R < 2 * (a * 2^k)) :
    cut_outer_step D N a R (B + K*(R^p - a^p)) := by
  induction k generalizing a with
  | zero =>
    have h := hlast a har (by simpa using hk)
    exact cut_outer_mono h (le_add_of_nonneg_right (mul_nonneg hK
      (sub_nonneg.mpr (Real.rpow_le_rpow ha.le har hp.le))))
  | succ k ih =>
    by_cases h : 2*a ≤ R
    · have h' := ih (a := 2*a) (by positivity) (by linarith) h
        (by rw [pow_succ] at hk; convert hk using 1; ring)
      refine cut_outer_mono (cut_outer_join hn (hfull a ha hs h) h') ?_
      rw [hinc a ha]
      exact le_of_eq (by ring)
    · exact cut_outer_mono (hlast a har (lt_of_not_ge h))
        (le_add_of_nonneg_right (mul_nonneg hK
          (sub_nonneg.mpr (Real.rpow_le_rpow ha.le har hp.le))))

end RieszChaos.ProofsB
