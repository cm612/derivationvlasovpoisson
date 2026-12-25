module

public import ChaosF.Section9.Proofs.LngCLaunchSlow
public import ChaosF.Section9.Proofs.LngASlowMass
public import ChaosF.Section9.Proofs.LngASlowTree

/-! From omission of slow-tree witnesses to the deterministic slow component bound. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set Classical

/-- A surviving oversized slow component would supply a slow-tree witness avoiding the omission. -/
lemma lngC_slow_det {N d : ℕ} (hN : 1 ≤ N) (P : Pm) (D : Block N) (hd : d ≤ P.m₀)
    (hk : P.κ ≤ 1 / 100000) (U : Finset (Fin N)) (hu : U ⊆ D.O)
    (hU : ∀ e : Fin (d + 1) ↪ Fin N, (fun j => D.γ 0 (e j)) ∈ lngA_stree
      (lngA_slow_edge D.φ D.t₀ N) d → ∃ j, e j ∈ U) :
    ∀ i, i ∉ D.O → ((Finset.univ.filter fun j =>
      (SimpleGraph.fromRel fun l l' => l ∉ D.O ∧ l' ∉ D.O ∧
        Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) l l').Reachable i j).card : ℝ) ≤ P.m₀ := by
  let G := SimpleGraph.fromRel fun l l' => l ∉ D.O ∧ l' ∉ D.O ∧
    Meets D (P.Lv N * sc (xT + xf) N) (P.Lv N * sc xVd N) l l'
  intro i hi
  change ((Finset.univ.filter fun j => G.Reachable i j).card : ℝ) ≤ P.m₀
  by_contra! hgt
  have hcard : P.m₀ < (Finset.univ.filter fun j => G.Reachable i j).card := by exact_mod_cast hgt
  obtain ⟨e, he₀, he⟩ := lngC_slow_enum G i (hd.trans_lt hcard)
  have hedge (x y : Fin N) (h : G.Adj x y) :
      y ∉ D.O ∧ (D.γ 0 x, D.γ 0 y) ∈ lngA_slow_edge D.φ D.t₀ N := by
    dsimp only [G] at h
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h
    · exact ⟨h.2.1, lngA_slow_of_meets hN D P hk x y h.2.2⟩
    · exact ⟨h.1, lngA_slow_symm (lngA_slow_of_meets hN D P hk y x h.2.2)⟩
  have htree : (fun j => D.γ 0 (e j)) ∈ lngA_stree (lngA_slow_edge D.φ D.t₀ N) d := by
    intro j
    obtain ⟨k, hkj, hlink⟩ := he j
    exact ⟨k, hkj, (hedge _ _ hlink).2⟩
  have havoid (j : Fin (d + 1)) : e j ∉ D.O := by
    refine Fin.cases ?_ ?_ j
    · simpa only [he₀] using hi
    · intro k
      obtain ⟨l, _, hlink⟩ := he k
      exact (hedge (e l) (e k.succ) hlink).1
  obtain ⟨j, hj⟩ := hU e htree
  exact havoid j (hu hj)

end ChaosF.Proofs
