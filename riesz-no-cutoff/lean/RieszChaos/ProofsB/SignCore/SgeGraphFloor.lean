module

public import RieszChaos.ProofsB.SignCore.SgeHullCost
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Cost of attaching at most 64 blocks to a fixed block -/
@[expose] public section
namespace RieszChaos.ProofsB

theorem sge_graph_floor {r : ℕ} (hr : r ≤ 64) {w : Finset (Fin r) → ℝ}
    (h0 : ∀ E, 0 ≤ w E) (h1 : ∀ E, w E ≤ 1)
    {N β : ℝ} (hN : 1 ≤ N) (hc : sgeHullCost (Fin r) ≤ N)
    (hb : N^(-1:ℝ) ≤ β) (i : Fin r)
    (hp : ∀ j, i ≠ j → N^(-2:ℝ) ≤ sgqHull w {i,j}) (E : Finset (Fin r)) :
    N^(-500:ℝ) ≤ β * sgqHull w (insert i E) := by
  have hn : 0 < N := by linarith
  have h2 (j) : sgeHullCost (Fin r) * N^(-3:ℝ) ≤ sgqHull w {i,j} := by
    have hw : N^(-2:ℝ) ≤ sgqHull w {i,j} := by
      by_cases hij : i = j
      · subst j
        rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), sgq8_hull_one]
        exact Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
      exact hp j hij
    apply le_trans _ hw
    apply le_trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hn.le _))
    conv_lhs => lhs; rw [← Real.rpow_one N]
    rw [← Real.rpow_add hn]
    norm_num
  have hw := sge_hull_lower h0 h1 (Real.rpow_nonneg hn.le _) i h2 E
  have he : (E.card : ℝ) ≤ 64 := by
    exact_mod_cast (show E.card ≤ 64 by
      simpa using E.card_le_univ.trans (show Fintype.card (Fin r) ≤ 64 by simpa))
  refine le_trans ?_ (mul_le_mul hb hw (by positivity) ((Real.rpow_nonneg hn.le _).trans hb))
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]
  exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)

#print axioms sge_graph_floor
end RieszChaos.ProofsB
