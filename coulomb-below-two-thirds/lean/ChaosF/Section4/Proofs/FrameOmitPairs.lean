module
public import ChaosF.Section4.Proofs.FrameFineCanonicalCompare
public import ChaosF.Section6.Proofs.PairCapAssembly
public import ChaosF.Section9.LongDefs

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

noncomputable def frameOmitTri {ι : Type*} [LinearOrder ι] (S : Finset ι) : Finset (ι×ι) :=
  (S.product S).filter fun p=>p.1<p.2

noncomputable def frameOmittedTri {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Finset ι) : Finset (ι×ι) :=
  frameOmitTri Finset.univ\frameOmitTri S

theorem frame_omit_tri_mem {ι : Type*} [LinearOrder ι] (S : Finset ι) (p : ι×ι) :
    p∈frameOmitTri S ↔ p.1∈S ∧ p.2∈S ∧ p.1<p.2 := by
  simp only [frameOmitTri,mem_filter,mem_product,and_assoc]

theorem frame_omitted_mem {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Finset ι) (p : ι×ι) :
    p∈frameOmittedTri S ↔ p.1<p.2 ∧ (p.1∉S∨p.2∉S) := by
  classical
  simp only [frameOmittedTri,mem_sdiff,frame_omit_tri_mem,mem_univ,true_and]
  tauto

theorem frame_omit_tri_sum {ι : Type*} [LinearOrder ι] (S : Finset ι) (f : ι→ι→ℝ) :
    ∑ p ∈ frameOmitTri S,f p.1 p.2=frameFinePairs S f := by
  simp only [frameOmitTri,frameFinePairs,sum_filter,sum_product]

theorem frame_omitted_sum {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Finset ι) (f : ι→ι→ℝ) :
    frameFinePairs Finset.univ f-frameFinePairs S f=∑ p∈frameOmittedTri S,f p.1 p.2 := by
  classical
  have hsub : frameOmitTri S⊆frameOmitTri (Finset.univ : Finset ι) := by
    intro p hp
    simp only [frame_omit_tri_mem,mem_univ,true_and] at hp ⊢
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

/-- Canonical orientation of a mixed triangular pair: its member of J
is always the first endpoint. This converts the triangular mixed cost
into the exact directed mixed_pairs row. -/
noncomputable def frameOmitOrient {ι : Type*} [DecidableEq ι] (J : Finset ι) (p : ι×ι) : ι×ι :=
  if p.1∈J then p else p.swap

theorem frame_omit_mixed_rows {ι : Type*} [Fintype ι] [LinearOrder ι]
    (J : Finset ι) (P : ι→ι→Prop) (hP : ∀ i j,P i j↔P j i)
    (w : ι→ι→ℝ) (hw : ∀ i j,0≤w i j) (hsym : ∀ i j,w i j=w j i) :
    ∑ p∈(frameOmitTri (Finset.univ : Finset ι)).filter
      (fun p=>P p.1 p.2 ∧ ((p.1∈J ∧ p.2∉J)∨(p.2∈J ∧ p.1∉J))),w p.1 p.2≤
      ∑ i∈J,∑ j∈Finset.univ.filter (fun j=>j∉J ∧ P i j),w i j := by
  let X := (frameOmitTri (Finset.univ : Finset ι)).filter
      (fun p=>P p.1 p.2 ∧ ((p.1∈J ∧ p.2∉J)∨(p.2∈J ∧ p.1∉J)))
  let Y := (J.product Jᶜ).filter (fun p=>P p.1 p.2)
  let φ := frameOmitOrient J
  have horder (p : ι×ι) (hp : p∈X) : p.1<p.2 :=
    (frame_omit_tri_mem _ _).mp (mem_filter.mp hp).1 |>.2.2
  have hinj : Set.InjOn φ X := by
    intro p hp q hq he
    have hp' := horder p hp
    have hq' := horder q hq
    by_cases hpi : p.1∈J <;> by_cases hqi : q.1∈J
    · simpa [φ,frameOmitOrient,hpi,hqi] using he
    · have he' : p=q.swap := by simpa [φ,frameOmitOrient,hpi,hqi] using he
      have ho : q.2<q.1 := by simpa [he'] using hp'
      exact (lt_asymm hq' ho).elim
    · have he' : p.swap=q := by simpa [φ,frameOmitOrient,hpi,hqi] using he
      have ho : p.2<p.1 := by simpa [←he'] using hq'
      exact (lt_asymm hp' ho).elim
    · have he' : p.swap=q.swap := by simpa [φ,frameOmitOrient,hpi,hqi] using he
      exact by simpa using congrArg Prod.swap he'
  have hm : X.image φ⊆Y := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hPp,hmix⟩ := (mem_filter.mp hp).2
    by_cases hpi : p.1∈J
    · have hpj : p.2∉J := by tauto
      simp [Y,φ,frameOmitOrient,hpi,hpj,hPp]
    · have hpj : p.2∈J := by tauto
      simp [Y,φ,frameOmitOrient,hpi,hpj,(hP _ _).mp hPp]
  have he (p : ι×ι) : w (φ p).1 (φ p).2=w p.1 p.2 := by
    unfold φ frameOmitOrient
    split
    · rfl
    · exact hsym _ _
  calc
    _ = ∑ p∈X.image φ,w p.1 p.2 := by
      rw [sum_image hinj]
      exact sum_congr rfl fun p _=>(he p).symm
    _ ≤ ∑ p∈Y,w p.1 p.2 := sum_le_sum_of_subset_of_nonneg hm (fun p _ _=>hw _ _)
    _ = _ := by
      simp only [Y,sum_filter,sum_product]
      apply sum_congr rfl
      intro i hi
      rw [←sum_filter]
      congr 1
      ext j
      simp

/-- Below the contact radius d, a pair with one omitted endpoint has
both endpoints omitted, because S is component-closed. -/
theorem frame_omitted_close_both {N : ℕ} (I : Step N) (Z : ℝ→Config N) (S : Finset (Fin N))
    {Λ : ℝ} {m : ℕ} (hS : I.IsList Z Λ m S) (u : ℝ) (hu : u∈Icc I.a I.b)
    (i j : Fin N) (hij : i≠j) (hd : ‖(Z u i).1-(Z u j).1‖≤I.d)
    (hO : i∉S∨j∉S) : i∉S ∧ j∉S := by
  have hadj : (I.graph Z).Adj i j := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hij,Or.inl ⟨u,hu,hd⟩⟩
  have hic : i∈I.comp Z j := mem_filter.mpr ⟨mem_univ _,hadj.symm.reachable⟩
  have hjc : j∈I.comp Z i := mem_filter.mpr ⟨mem_univ _,hadj.reachable⟩
  rcases hO with hi|hj
  · exact ⟨hi,fun hj=>hi (hS.closed j hj hic)⟩
  · exact ⟨fun hi=>hj (hS.closed i hi hjc),hj⟩

end ChaosF.Proofs
