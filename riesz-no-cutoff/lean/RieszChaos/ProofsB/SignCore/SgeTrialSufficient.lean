module

public import RieszChaos.ProofsB.SignCore.SgeGraphTrial

/-! # Uniform weight conditions for the endpoint criterion -/
@[expose] public section
namespace RieszChaos.ProofsB
open Filter

theorem sge_trial_sufficient (D : CutTrial) {r m : ℕ} (hr : r ≤ 64) (hm : 1 ≤ m)
    {κ : ℝ} (hκ : 0 < κ) (hs : κ ≤ predictionKappa) :
    ∀ᶠ N₀ : ℕ in atTop, ∀ p : SgmPar D r N₀, ∀ x : SgmX r,
      SgwEdge (sgmW₀ κ p x) ((p.N:ℝ)^(-κ)) →
      (∀ i j, 0 < sgmW κ m p {i,j} x) ∧
      (∀ i j k, sgmW κ m p {i,j} x * sgmW κ m p {j,k} x ≤
        sgeHullCost (Fin r)^2 * sgmW κ m p {i,k} x) ∧
      ∀ i E, (p.N:ℝ)^(-500:ℝ) ≤ sgmBeta κ p * sgmW κ m p (insert i E) x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (sgeHullCost (Fin r))
  filter_upwards [sge_trial_block D r m hκ, eventually_ge_atTop n] with N₀ hb hc p x he
  have h1 := hb p x he
  have hN : sgeHullCost (Fin r) ≤ p.N :=
    hn.le.trans (by exact_mod_cast hc.trans p.hN.1)
  refine ⟨?_, sge_hull_chain (fun F => sgwAn_nonneg he.nonneg m _) h1,
    sge_trial_graph_floor hr p x hκ.le hs hm h1 hN⟩
  intro i j
  by_cases hij : i = j
  · subst j
    simp [sgmW, sgq8_hull_one]
  have hp : 0 < p.N := p.hN.2
  exact lt_of_lt_of_le (by positivity) (sge_trial_pair_floor p x hκ.le hm h1 hij)

open Metric in
theorem sge_trial_ball {D : CutTrial} {r N₀ : ℕ} (p : SgmPar D r N₀)
    {δ δ₀ : ℝ} {x : SgmX r} (hx : x ∈ sgmU δ δ₀ p) :
    closedBall x δ ⊆ sgmU (2 * δ) δ₀ p := by
  obtain ⟨z,hz,hxz⟩ := mem_thickening_iff.mp hx
  intro y hy
  refine mem_thickening_iff.mpr ⟨z,hz,?_⟩
  exact (dist_triangle y x z).trans_lt (by linarith [mem_closedBall.mp hy])

#print axioms sge_trial_sufficient
#print axioms sge_trial_ball
end RieszChaos.ProofsB
