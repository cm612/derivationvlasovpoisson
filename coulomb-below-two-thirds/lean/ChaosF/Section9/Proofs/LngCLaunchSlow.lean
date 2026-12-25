module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

/-! Extract a rooted tree witness from an oversized slow component. -/

@[expose] public section

namespace ChaosF.Proofs

open Classical

/-- A large reachable set has a rooted enumeration with a parent earlier than each child. -/
theorem lngC_slow_enum {N d : ℕ} (G : SimpleGraph (Fin N)) (i : Fin N)
    (h : d < (Finset.univ.filter fun j => G.Reachable i j).card) :
    ∃ e : Fin (d + 1) ↪ Fin N, e 0 = i ∧ ∀ u : Fin d,
      ∃ j : Fin (d + 1), j.val < u.val + 1 ∧ G.Adj (e j) (e u.succ) := by
  induction d with
  | zero =>
    refine ⟨⟨fun _ => i, ?_⟩, rfl, fun u => u.elim0⟩
    intro x y _
    exact Fin.ext (by have hx := x.isLt; have hy := y.isLt; omega)
  | succ d ih =>
    obtain ⟨e, he₀, he⟩ := ih (by omega)
    let A := Finset.univ.image e
    have hA : A.card = d + 1 := by
      rw [show A = Finset.univ.image e from rfl, Finset.card_image_of_injective _ e.injective,
        Finset.card_univ, Fintype.card_fin]
    have hiA : i ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, he₀⟩
    have hcard : A.card < (Finset.univ.filter fun j => G.Reachable i j).card := by omega
    obtain ⟨k, hk, hkA⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    obtain ⟨p⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨b, _, hbA, hbNot⟩ := p.exists_boundary_dart (A : Set (Fin N)) hiA hkA
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hbA)
    have hnew : b.snd ∉ Set.range e := by
      rintro ⟨u, hu⟩
      exact hbNot (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hu⟩)
    let e' : Fin (d + 1 + 1) ↪ Fin N :=
      ⟨Fin.snoc e b.snd, Fin.snoc_injective_of_injective e.injective hnew⟩
    change ∃ g : Fin (d + 1 + 1) ↪ Fin N, g 0 = i ∧ ∀ u : Fin (d + 1),
      ∃ k : Fin (d + 1 + 1), k.val < u.val + 1 ∧ G.Adj (g k) (g u.succ)
    refine ⟨e', ?_, ?_⟩
    · simpa only [e', Function.Embedding.coeFn_mk, Fin.snoc_apply_zero] using he₀
    · intro u
      induction u using Fin.lastCases with
      | cast u =>
        obtain ⟨l, hl, hadj⟩ := he u
        refine ⟨l.castSucc, hl, ?_⟩
        simpa only [e', Function.Embedding.coeFn_mk, ← Fin.castSucc_succ, Fin.snoc_castSucc] using hadj
      | last =>
        refine ⟨j.castSucc, j.isLt, ?_⟩
        simpa only [e', Function.Embedding.coeFn_mk, Fin.succ_last, Fin.snoc_last,
          Fin.snoc_castSucc, hj] using b.adj

end ChaosF.Proofs
