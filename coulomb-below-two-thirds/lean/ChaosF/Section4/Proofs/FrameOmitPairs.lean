module
public import ChaosF.Section4.Proofs.FrameOmitFinite
public import ChaosF.Section9.LongDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

/-- Below the contact radius d, a pair with one omitted endpoint has
both endpoints omitted, because S is component-closed. -/
theorem frame_omitted_close_both {N : ℕ} (I : Step N) (Z : ℝ→Config N) (S : Finset (Fin N))
    {Λ : ℝ} {m : ℕ} (hS : I.IsList Z Λ m S) (u : ℝ) (hu : u∈Icc I.a I.b)
    (i j : Fin N) (hij : i≠j) (hd : ‖(Z u i).1-(Z u j).1‖≤I.d)
    (hO : i∉S∨j∉S) : i∉S ∧ j∉S := by
  have hadj : (I.graph Z).Adj i j := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hij,Or.inl ⟨u,hu,hd⟩⟩
  have hic : i∈I.comp Z j := mem_filter.mpr ⟨Finset.mem_univ _,hadj.symm.reachable⟩
  have hjc : j∈I.comp Z i := mem_filter.mpr ⟨Finset.mem_univ _,hadj.reachable⟩
  rcases hO with hi|hj
  · exact ⟨hi,fun hj=>hi (hS.closed j hj hic)⟩
  · exact ⟨fun hi=>hj (hS.closed i hi hjc),hj⟩

end ChaosF.Proofs
