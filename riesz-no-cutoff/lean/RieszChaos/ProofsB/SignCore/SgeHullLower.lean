module

public import RieszChaos.ProofsB.SignCore.Sgq8
public import RieszChaos.ProofsB.SignCore.SgwBasic

/-! # Lower bounds for the connected graph weights -/
@[expose] public section
namespace RieszChaos.ProofsB
open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sge_le_hull {w : Finset ι → ℝ} (h0 : ∀ F, 0 ≤ w F)
    (h1 : ∀ F, w F ≤ 1) (E : Finset ι) : w E ≤ sgqHull w E := by
  classical
  by_cases h : E.card ≤ 1
  · rw [sgq8_hull_small h]
    exact h1 E
  have hc : SgqConn {E} := by
    intro G hG hn he
    obtain ⟨F,hF⟩ := hn
    have heq := mem_singleton.mp (hG hF)
    exact (he (Subset.antisymm hG (singleton_subset_iff.mpr (heq ▸ hF)))).elim
  rw [sgq8_hull_big (by omega : 2 ≤ E.card)]
  have hh := single_le_sum (s := univ) (f := sgq8T w E)
    (fun F _ => sgq8T_nonneg h0 E F) (mem_univ {E})
  simpa [sgq8T, hc] using hh

theorem sge_edge_le_pair {ω : Sym2 ι → ℝ} (h0 : ∀ e, 0 ≤ ω e)
    {m : ℕ} (hm : 1 ≤ m) {i j : ι} (hij : i ≠ j) :
    ω s(i,j) ≤ sgwAn ω m {i,j} := by
  classical
  let G : Finset (Sym2 ι) := {s(i,j)}
  have hv : sgwVerts G = {i,j} := by
    ext a
    simp [sgw_mem_verts, G, Sym2.mem_iff]
  have hc : SgwConn G := by
    refine sgw_conn_of_root (c := i) ?_ ?_
    · simp [G, hij]
    · rw [hv]
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact sgwJoin_edge (mem_singleton_self _)
  have hcard : 2 ≤ ({i,j} : Finset ι).card := by simp [hij]
  rw [sgwAn_big hcard]
  let f := fun H : Finset (Sym2 ι) =>
    if H.card ≤ m ∧ SgwConn H ∧ ({i,j} : Finset ι) ⊆ sgwVerts H
    then ∏ e ∈ H, ω e else 0
  have hf (H) (_ : H ∈ (univ : Finset (Finset (Sym2 ι)))) : 0 ≤ f H := by
    dsimp [f]
    split
    · exact prod_nonneg fun e _ => h0 e
    · exact le_rfl
  have ht : f G = ω s(i,j) := by
    have hG : G.card ≤ m := by simpa [G] using hm
    simp only [f, hG, hc, hv, Subset.refl, and_self, ↓reduceIte]
    exact prod_singleton _ _
  exact ht ▸ single_le_sum hf (mem_univ G)

#print axioms sge_le_hull
#print axioms sge_edge_le_pair
end RieszChaos.ProofsB
