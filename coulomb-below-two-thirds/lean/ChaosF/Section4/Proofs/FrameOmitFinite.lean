module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Tauto
public import ChaosF.Section4.Proofs.FrameFineCanonicalCompare

@[expose] public section
namespace ChaosF.Proofs
open Finset Set Classical

noncomputable def frameOmitTri {ι : Type*} [LinearOrder ι] (S : Finset ι) : Finset (ι×ι) :=
  (S ×ˢ S).filter fun p=>p.1<p.2

noncomputable def frameOmittedTri {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Finset ι) : Finset (ι×ι) :=
  frameOmitTri Finset.univ\frameOmitTri S

theorem frame_omit_tri_mem {ι : Type*} [LinearOrder ι] (S : Finset ι) (p : ι×ι) :
    p∈frameOmitTri S ↔ p.1∈S ∧ p.2∈S ∧ p.1<p.2 := by
  simp only [frameOmitTri,mem_filter,Finset.mem_product,and_assoc]

theorem frame_omitted_mem {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Finset ι) (p : ι×ι) :
    p∈frameOmittedTri S ↔ p.1<p.2 ∧ (p.1∉S∨p.2∉S) := by
  classical
  simp only [frameOmittedTri,Finset.mem_sdiff,frame_omit_tri_mem,Finset.mem_univ,true_and]
  tauto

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
  let Y := (J ×ˢ Jᶜ).filter (fun p=>P p.1 p.2)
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
      simp only [Y,sum_filter,Finset.sum_product]
      apply sum_congr rfl
      intro i hi
      have hJ : Jᶜ=Finset.univ.filter (fun j=>j∉J) := by
        ext j
        simp
      rw [hJ,sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj : j∈J <;> by_cases hp : P i j <;> simp [hj,hp]

/-- The omitted triangular sum of a symmetric positive weight is paid
by rows rooted at the omitted labels, without multiplying by N again. -/
theorem frame_omitted_rows {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Finset ι)
    (w : ι→ι→ℝ) (hw : ∀ i j,0≤w i j) (hsym : ∀ i j,w i j=w j i) :
    ∑ p∈frameOmittedTri S,w p.1 p.2≤∑ i∈Sᶜ,∑ j∈Finset.univ.erase i,w i j := by
  classical
  let O := frameOmittedTri S
  let D := (Sᶜ ×ˢ (Finset.univ : Finset ι)).filter (fun p=>p.1≠p.2)
  let φ := frameOmitOrient Sᶜ
  have horder (p : ι×ι) (hp : p∈O) : p.1<p.2 := ((frame_omitted_mem S p).mp hp).1
  have hinj : Set.InjOn φ O := by
    intro p hp q hq he
    have hp' := horder p hp
    have hq' := horder q hq
    by_cases hpi : p.1∈Sᶜ <;> by_cases hqi : q.1∈Sᶜ
    · simpa [φ,frameOmitOrient,hpi,hqi] using he
    · have he' : p=q.swap := by simpa [φ,frameOmitOrient,hpi,hqi] using he
      have ho : q.2<q.1 := by simpa [he'] using hp'
      exact (lt_asymm hq' ho).elim
    · have he' : p.swap=q := by simpa [φ,frameOmitOrient,hpi,hqi] using he
      have ho : p.2<p.1 := by simpa [←he'] using hq'
      exact (lt_asymm hp' ho).elim
    · have he' : p.swap=q.swap := by simpa [φ,frameOmitOrient,hpi,hqi] using he
      exact by simpa using congrArg Prod.swap he'
  have hm : O.image φ⊆D := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    have ho := (frame_omitted_mem S p).mp hp
    by_cases hi : p.1∈Sᶜ
    · simp [D,φ,frameOmitOrient,hi,ho.1.ne]
    · have hi' : p.1∈S := by simpa using hi
      have hj : p.2∈Sᶜ := Finset.mem_compl.mpr (ho.2.resolve_left (not_not.mpr hi'))
      simp [D,φ,frameOmitOrient,hi,hj,ho.1.ne']
  have he (p : ι×ι) : w (φ p).1 (φ p).2=w p.1 p.2 := by
    unfold φ frameOmitOrient
    split
    · rfl
    · exact hsym _ _
  calc
    _ = ∑ p∈O.image φ,w p.1 p.2 := by
      rw [sum_image hinj]
      exact sum_congr rfl fun p _=>(he p).symm
    _ ≤ ∑ p∈D,w p.1 p.2 :=
      sum_le_sum_of_subset_of_nonneg hm (fun p _ _=>hw _ _)
    _ = _ := by
      simp only [D,sum_filter,Finset.sum_product]
      apply sum_congr rfl
      intro i _
      rw [←sum_filter]
      congr 1
      ext j
      simp [ne_comm]

theorem frame_omit_gate_tri {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S B : Finset ι) (P : ι→ι→Prop) (w : ι→ι→ℝ)
    (hB : frameOmitTri B⊆frameOmittedTri S) :
    ∑ p∈frameOmittedTri S,(if p.1∈B ∧ p.2∈B ∧ P p.1 p.2 then w p.1 p.2 else 0)=
      ∑ i∈B,∑ j∈B.filter (fun j=>i<j ∧ P i j),w i j := by
  classical
  have he : (frameOmittedTri S).filter (fun p=>p.1∈B ∧ p.2∈B ∧ P p.1 p.2)=
      (frameOmitTri B).filter (fun p=>P p.1 p.2) := by
    ext p
    simp only [mem_filter,frame_omit_tri_mem]
    constructor
    · intro hp
      exact ⟨⟨hp.2.1,hp.2.2.1,(frame_omitted_mem _ _).mp hp.1 |>.1⟩,hp.2.2.2⟩
    · intro hp
      exact ⟨hB ((frame_omit_tri_mem _ _).mpr hp.1),hp.1.1,hp.1.2.1,hp.2⟩
  rw [←sum_filter,he]
  simp only [frameOmitTri,filter_filter,sum_filter,Finset.sum_product]


end ChaosF.Proofs
