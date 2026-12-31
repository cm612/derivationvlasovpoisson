module

public import RieszChaos.ProofsB.SignCore.SgePathGraphSum
public import RieszChaos.ProofsB.SignCore.SgePathKickGraph
public import RieszChaos.ProofsB.SignCore.SgePathSeed
public import RieszChaos.ProofsB.S5.S5DerivAux

@[expose] public section

open MeasureTheory Set Function Finset
open scoped Interval

namespace RieszChaos.ProofsB

/-- A single scaled path update, from the free path and the integrated force
summands. The force bounds are allowed to vary with the offset and neighbour. -/
theorem sge_path_update_graph {V : Type*} [Fintype V] [DecidableEq V]
    {ω : Sym2 V → ℝ} {M m n : ℕ} {C D K L B b h u : ℝ}
    (hw : SgeStepWeights ω M C D) (hD : 0 ≤ D) (hM : n*m + (n*m+1) ≤ M)
    (hn : 0 < n) (hB : 1 ≤ B)
    (hb : 0 < b) (hh : 0 < h) (hu : 0 ≤ u) (huh : u ≤ h)
    (p : V) (S : Finset V) (hS : S ⊆ univ.erase p)
    (x : V → Phase) (e : Fin n → V × {v : Phase // ‖v‖ ≤ 1})
    (P : ℝ → (V → Phase) → Phase) (Q : V → ℝ → (V → Phase) → Phase)
    (G : V → Phase × Phase → Pos) (cap : V → ℕ → ℝ)
    (hcap : ∀ q ∈ S, ∀ j ≤ n, 0 ≤ cap q j)
    (hjets : ∀ q ∈ S, SgePathTimeJets (fun y t => G q (P t y, Q q t y)) n u (cap q))
    (hP : ∀ t ∈ Icc 0 u, ContDiffAt ℝ n (P t) x)
    (hQ : ∀ q ∈ S, ∀ t ∈ Icc 0 u, ContDiffAt ℝ n (Q q t) x)
    (hG : ∀ q ∈ S, ∀ t ∈ Icc 0 u, ContDiffAt ℝ n (G q) (P t x, Q q t x))
    (hleft : ∀ t ∈ Icc 0 u, ∀ j, 0 < j → j ≤ n →
      ∀ a : Fin j → V × {v : Phase // ‖v‖ ≤ 1},
        ‖iteratedFDeriv ℝ j (P t) x (fun i => Pi.single (a i).1 (a i).2.val)‖ ≤
          (L * B) * sgwAn ω m (insert p (sgeDirLabels a)))
    (hright : ∀ q ∈ S, ∀ t ∈ Icc 0 u, ∀ j, 0 < j → j ≤ n →
      ∀ a : Fin j → V × {v : Phase // ‖v‖ ≤ 1},
        ‖iteratedFDeriv ℝ j (Q q t) x (fun i => Pi.single (a i).1 (a i).2.val)‖ ≤
          (L * B) * sgwAn ω m (insert q (sgeDirLabels a)))
    (H : V → ℝ → ℝ) (hK : 0 ≤ K)
    (hHi : ∀ q ∈ S, IntervalIntegrable (H q) volume 0 u)
    (hH0 : ∀ q ∈ S, ∀ t ∈ Icc 0 u, 0 ≤ H q t)
    (houter : ∀ q ∈ S, ∀ t ∈ Icc 0 u, ∀ j, 0 < j → j ≤ n →
      ‖iteratedFDeriv ℝ j (G q) (P t x, Q q t x)‖ * L^j ≤ H q t)
    (hlink : ∀ q ∈ S, (h / b) * (∫ t in (0 : ℝ)..u, H q t) ≤ K * ω s(p,q)) :
    ‖iteratedFDeriv ℝ n
      (fun y => freeScaled h u (y p) + ∑ q ∈ S, sgePathKick b h u (fun t => G q (P t y, Q q t y))) x
      (fun i => Pi.single (e i).1 (e i).2.val)‖ ≤
      (2 + (Fintype.card (OrderedFinpartition n) : ℝ) * (K * B^n) * ((2*C)^n * D * C)) *
        sgwAn ω (n*m + (n*m+1)) (insert p (sgeDirLabels e)) := by
  let dir (a : V × {v : Phase // ‖v‖ ≤ 1}) : V → Phase := Pi.single a.1 a.2.val
  let g (q : V) (y : V → Phase) := sgePathKick b h u (fun t => G q (P t y, Q q t y))
  let f (y : V → Phase) := freeScaled h u (y p)
  have hg (q : V) (hq : q ∈ S) : ContDiffAt ℝ n (g q) x := by
    have hPrim := sge_path_timeJets_primitive hu (hcap q hq) (hjets q hq)
    have hDbl := sge_path_timeJets_primitive hu
      (fun j hj => mul_nonneg (hcap q hq j hj) hu) hPrim
    have hmem : u ∈ Icc (0 : ℝ) u := ⟨hu, le_rfl⟩
    apply ContDiff.contDiffAt
    exact ((hDbl.smooth u hmem).const_smul (b⁻¹ : ℝ)).prodMk
      ((hPrim.smooth u hmem).const_smul (h / b : ℝ))
  have hfree : ContDiff ℝ n (freeScaled h u) := by
    rw [← show (⇑(freeScaledCLM h u) : Phase → Phase) = freeScaled h u from
      funext (freeScaledCLM_apply h u)]
    exact (freeScaledCLM h u).contDiff
  have hf : ContDiffAt ℝ n f x := by
    let π : (V → Phase) →L[ℝ] Phase := ContinuousLinearMap.proj p
    change ContDiffAt ℝ n (freeScaled h u ∘ π) x
    exact (hfree.comp π.contDiff).contDiffAt
  have hsum : ContDiffAt ℝ n (fun y => ∑ q ∈ S, g q y) x := ContDiffAt.sum hg
  have hGsum := sge_path_graph_sum hw hD hM (mul_nonneg hK (pow_nonneg (zero_le_one.trans hB) _))
    p S hS hg dir e fun q hq =>
      sge_path_kick_graph hw.wnonneg hn hB hb hh hu huh p q x dir e P (Q q) (G q) (cap q)
        (hcap q hq) (hjets q hq) hP (hQ q hq) (hG q hq) hleft (hright q hq)
        (H q) (hHi q hq) (hH0 q hq) (houter q hq) (hlink q hq)
  have hbase := sge_path_base_graph hfree ω hw.edge (n*m + (n*m+1)) p x
    (fun i => (e i |>.1, (e i).2.val)) (fun i => (e i).2.property) (by norm_num : (0 : ℝ) ≤ 2)
    ((norm_iteratedFDeriv_freeScaled hh hu huh n hn (x p)).trans (by split <;> norm_num))
  change ‖iteratedFDeriv ℝ n (f + (fun y => ∑ q ∈ S, g q y)) x (dir ∘ e)‖ ≤ _
  rw [iteratedFDeriv_add_apply hf hsum, ContinuousMultilinearMap.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add hbase hGsum).trans_eq (by rw [add_mul]; rfl))

#print axioms sge_path_update_graph

end RieszChaos.ProofsB
