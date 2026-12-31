module

public import RieszChaos.ProofsB.SignCore.SgePathKick
public import RieszChaos.ProofsB.SignCore.SgeStepUpdate

@[expose] public section

open MeasureTheory Set Function Finset
open scoped Interval

namespace RieszChaos.ProofsB

/-- Time integration converts the varying force derivative bound to a persistent edge weight. -/
theorem sge_path_kick_graph
    {V κ E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω : Sym2 V → ℝ} {m n : ℕ} {L B b h u K : ℝ}
    (hω : ∀ r A, 0 ≤ sgwAn ω r A)
    (hn : 0 < n) (hB : 1 ≤ B)
    (hb : 0 < b) (hh : 0 < h) (hu : 0 ≤ u) (huh : u ≤ h)
    (p q : V) (x : E) (dir : V × κ → E) (e : Fin n → V × κ)
    (P Q : ℝ → E → Phase) (G : Phase × Phase → Pos) (cap : ℕ → ℝ)
    (hcap : ∀ j ≤ n, 0 ≤ cap j)
    (hjets : SgePathTimeJets (fun y t => G (P t y, Q t y)) n u cap)
    (hP : ∀ t ∈ Icc 0 u, ContDiffAt ℝ n (P t) x)
    (hQ : ∀ t ∈ Icc 0 u, ContDiffAt ℝ n (Q t) x)
    (hG : ∀ t ∈ Icc 0 u, ContDiffAt ℝ n G (P t x, Q t x))
    (hleft : ∀ t ∈ Icc 0 u, ∀ j, 0 < j → j ≤ n → ∀ a : Fin j → V × κ,
      ‖iteratedFDeriv ℝ j (P t) x (dir ∘ a)‖ ≤
        (L * B) * sgwAn ω m (insert p (sgeDirLabels a)))
    (hright : ∀ t ∈ Icc 0 u, ∀ j, 0 < j → j ≤ n → ∀ a : Fin j → V × κ,
      ‖iteratedFDeriv ℝ j (Q t) x (dir ∘ a)‖ ≤
        (L * B) * sgwAn ω m (insert q (sgeDirLabels a)))
    (H : ℝ → ℝ) (hHi : IntervalIntegrable H volume 0 u)
    (hH0 : ∀ t ∈ Icc 0 u, 0 ≤ H t)
    (houter : ∀ t ∈ Icc 0 u, ∀ j, 0 < j → j ≤ n →
      ‖iteratedFDeriv ℝ j G (P t x, Q t x)‖ * L^j ≤ H t)
    (hlink : (h / b) * (∫ t in (0 : ℝ)..u, H t) ≤ K * ω s(p,q)) :
    ‖iteratedFDeriv ℝ n (fun y => sgePathKick b h u (fun t => G (P t y, Q t y))) x (dir ∘ e)‖ ≤
      ∑ c : OrderedFinpartition n, (K * B^n) *
        (ω s(p,q) * ∏ j : Fin c.length,
          (sgwAn ω m (insert p (sgeDirLabels (e ∘ c.emb j))) +
            sgwAn ω m (insert q (sgeDirLabels (e ∘ c.emb j))))) := by
  let w (c : OrderedFinpartition n) := ∏ j : Fin c.length,
    (sgwAn ω m (insert p (sgeDirLabels (e ∘ c.emb j))) +
      sgwAn ω m (insert q (sgeDirLabels (e ∘ c.emb j))))
  let W := ∑ c : OrderedFinpartition n, B^n * w c
  have hW : 0 ≤ W := sum_nonneg fun c _ =>
    mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) (prod_nonneg fun _ _ => add_nonneg (hω _ _) (hω _ _))
  have hloc (t : ℝ) (ht : t ∈ Icc 0 u) :
      ‖iteratedFDeriv ℝ n (fun y => G (P t y, Q t y)) x (dir ∘ e)‖ ≤ W * H t := by
    refine (sge_update_link hω hn hB (hH0 t ht) p q (hP t ht) (hQ t ht) (hG t ht) dir
      (hleft t ht) (hright t ht) (houter t ht) e).trans_eq ?_
    change (∑ c, (H t * B^n) * w c) = W * H t
    dsimp only [W]
    rw [sum_mul]
    exact sum_congr rfl fun c _ => by ring
  refine (sge_path_kick_direction hb hh hu huh hcap hjets x (dir ∘ e)
    (hHi.const_mul W) (fun t ht => mul_nonneg hW (hH0 t ht)) hloc).trans ?_
  rw [intervalIntegral.integral_const_mul]
  calc
    _ = W * ((h / b) * ∫ t in (0 : ℝ)..u, H t) := by ring
    _ ≤ W * (K * ω s(p,q)) := mul_le_mul_of_nonneg_left hlink hW
    _ = _ := by
      dsimp only [W]
      rw [sum_mul]
      exact sum_congr rfl fun c _ => by dsimp [w]; ring

#print axioms sge_path_kick_graph

end RieszChaos.ProofsB
