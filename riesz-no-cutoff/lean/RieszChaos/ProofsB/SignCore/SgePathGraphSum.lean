module

public import RieszChaos.ProofsB.SignCore.SgeStepUpdate

@[expose] public section

open Finset Function

namespace RieszChaos.ProofsB

/-- Sum integrated kick bounds over the actual neighbour set. The analytic
estimate is per kick, so each link can be integrated at its own time profile. -/
theorem sge_path_graph_sum {V κ E X : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ω : Sym2 V → ℝ} {M m n : ℕ} {C D K : ℝ}
    (h : SgeStepWeights ω M C D) (hD : 0 ≤ D) (hM : n*m + (n*m+1) ≤ M)
    (hK : 0 ≤ K) (p : V) (S : Finset V) (hS : S ⊆ univ.erase p)
    {x : E} {g : V → E → X} (hg : ∀ q ∈ S, ContDiffAt ℝ n (g q) x)
    (dir : V × κ → E) (e : Fin n → V × κ)
    (hterm : ∀ q ∈ S, ‖iteratedFDeriv ℝ n (g q) x (dir ∘ e)‖ ≤
      ∑ c : OrderedFinpartition n, K *
        (ω s(p,q) * ∏ j : Fin c.length,
          (sgwAn ω m (insert p (sgeDirLabels (e ∘ c.emb j))) +
            sgwAn ω m (insert q (sgeDirLabels (e ∘ c.emb j)))))) :
    ‖iteratedFDeriv ℝ n (fun y => ∑ q ∈ S, g q y) x (dir ∘ e)‖ ≤
      ((Fintype.card (OrderedFinpartition n) : ℝ) * K * ((2*C)^n * D * C)) *
        sgwAn ω (n*m + (n*m+1)) (insert p (sgeDirLabels e)) := by
  let A (c : OrderedFinpartition n) (j : Fin c.length) := sgeDirLabels (e ∘ c.emb j)
  let f (c : OrderedFinpartition n) (q : V) :=
    ω s(p,q) * ∏ j : Fin c.length, (sgwAn ω m (insert p (A c j)) + sgwAn ω m (insert q (A c j)))
  have hs (c : OrderedFinpartition n) :
      ∑ q ∈ S, f c q ≤ ((2*C)^n * D * C) *
        sgwAn ω (n*m + (n*m+1)) (insert p (sgeDirLabels e)) := by
    refine (sum_le_sum_of_subset_of_nonneg hS (fun q _ _ => ?_)).trans ?_
    · exact mul_nonneg (h.edge _) (prod_nonneg fun _ _ => add_nonneg (h.wnonneg _ _) (h.wnonneg _ _))
    · have hh := sge_product_sum h hD hM p (A c) (univ : Finset (Fin c.length))
        (by simpa using c.length_le)
      change _ ≤ ((2*C)^n * D * C) *
        sgwAn ω (n*m + (n*m+1)) (insert p (univ.biUnion fun j => sgeDirLabels (e ∘ c.emb j))) at hh
      rw [sge_partition_labels c e] at hh
      exact hh
  calc
    _ ≤ ∑ q ∈ S, ∑ c : OrderedFinpartition n, K * f c q :=
      (sge_step_sum hg _).trans (sum_le_sum hterm)
    _ = ∑ c : OrderedFinpartition n, K * ∑ q ∈ S, f c q := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ _c : OrderedFinpartition n, K * (((2*C)^n * D * C) *
        sgwAn ω (n*m + (n*m+1)) (insert p (sgeDirLabels e))) :=
      sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hs c) hK
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ]; ring

#print axioms sge_path_graph_sum

end RieszChaos.ProofsB
