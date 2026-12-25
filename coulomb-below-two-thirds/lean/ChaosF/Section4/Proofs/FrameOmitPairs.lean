module
public import ChaosF.Section4.Proofs.FrameOmitFinite
public import ChaosF.Section4.Proofs.FrameFineCanonicalCompare
public import ChaosF.Section6.Proofs.PairCapAssembly
public import ChaosF.Section9.LongDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

theorem frame_omit_tri_sum {ι : Type*} [LinearOrder ι] (S : Finset ι) (f : ι→ι→ℝ) :
    ∑ p ∈ frameOmitTri S,f p.1 p.2=frameFinePairs S f := by
  simp only [frameOmitTri,frameFinePairs,sum_filter,Finset.sum_product]

theorem frame_omitted_sum {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Finset ι) (f : ι→ι→ℝ) :
    frameFinePairs Finset.univ f-frameFinePairs S f=∑ p∈frameOmittedTri S,f p.1 p.2 := by
  classical
  have hsub : frameOmitTri S⊆frameOmitTri (Finset.univ : Finset ι) := by
    intro p hp
    simp only [frame_omit_tri_mem,Finset.mem_univ,true_and] at hp ⊢
    exact hp.2.2
  rw [←frame_omit_tri_sum,←frame_omit_tri_sum,frameOmittedTri]
  have h := Finset.sum_sdiff hsub (f:=fun p=>f p.1 p.2)
  linarith only [h]

/-- The omitted triangular sum of a symmetric positive weight is paid
by rows rooted at the omitted labels, without multiplying by N again. -/
theorem frame_omitted_rows {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Finset ι)
    (w : ι→ι→ℝ) (hw : ∀ i j,0≤w i j) (hsym : ∀ i j,w i j=w j i) :
    ∑ p∈frameOmittedTri S,w p.1 p.2≤∑ i∈Sᶜ,∑ j∈Finset.univ.erase i,w i j := by
  classical
  have h := pi_remove_pair_bound (Finset.univ : Finset ι) Sᶜ w hsym
  have he : (Finset.univ : Finset ι)\Sᶜ=S := by ext i; simp
  rw [he] at h
  change |frameFinePairs Finset.univ w-frameFinePairs S w|≤_ at h
  rw [frame_omitted_sum,abs_of_nonneg (sum_nonneg fun p _=>hw p.1 p.2)] at h
  have heabs (i j : ι) : |w i j|=w i j := abs_of_nonneg (hw i j)
  simpa only [Finset.univ_inter,heabs] using h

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
